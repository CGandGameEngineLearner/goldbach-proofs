import Mathlib
import Conjectures.GaussianBeal.SeventeenTwice.STLocal
namespace ST.Cb
open NumberField
namespace F102
def vs0 : List (Rep ⟨1,0⟩ ⟨65,11⟩) := [⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨5951,-3430⟩,⟨334,-271⟩,⟨1475,-1008⟩⟩,⟨-19,-64⟩,⟨⟨5951,-3430⟩,⟨334,-271⟩,⟨1475,-1008⟩⟩,⟨-23,-11⟩⟩,⟨⟨⟨-3246,-2327⟩,⟨6,255⟩,⟨913,-432⟩⟩,⟨34,-31⟩,⟨⟨-3246,-2327⟩,⟨6,255⟩,⟨913,-432⟩⟩,⟨9,-16⟩⟩,⟨⟨⟨89,-648⟩,⟨9,25⟩,⟨-207,-14⟩⟩,⟨6,1⟩,⟨⟨89,-648⟩,⟨9,25⟩,⟨-207,-14⟩⟩,⟨-2,0⟩⟩,⟨⟨⟨11621,35706⟩,⟨1331,-1811⟩,⟨-9102,-1540⟩⟩,⟨125,78⟩,⟨⟨11621,35706⟩,⟨1331,-1811⟩,⟨-9102,-1540⟩⟩,⟨36,118⟩⟩,⟨⟨⟨-4472,17061⟩,⟨-225,950⟩,⟨-309,4071⟩⟩,⟨176,99⟩,⟨⟨-4472,17061⟩,⟨-225,950⟩,⟨-309,4071⟩⟩,⟨-35,45⟩⟩,⟨⟨⟨24830,17079⟩,⟨-1663,1017⟩,⟨528,-7568⟩⟩,⟨74,-119⟩,⟨⟨24830,17079⟩,⟨-1663,1017⟩,⟨528,-7568⟩⟩,⟨-35,-49⟩⟩,⟨⟨⟨-1,402⟩,⟨-16,-37⟩,⟨193,-80⟩⟩,⟨5,8⟩,⟨⟨-1,402⟩,⟨-16,-37⟩,⟨193,-80⟩⟩,⟨-1,1⟩⟩,⟨⟨⟨258,-629⟩,⟨57,38⟩,⟨-83,115⟩⟩,⟨-20,-53⟩,⟨⟨258,-629⟩,⟨57,38⟩,⟨-83,115⟩⟩,⟨9,7⟩⟩,⟨⟨⟨3808,813⟩,⟨-109,-209⟩,⟨-601,806⟩⟩,⟨13,-28⟩,⟨⟨3808,813⟩,⟨-109,-209⟩,⟨-601,806⟩⟩,⟨-3,9⟩⟩,⟨⟨⟨5484,7791⟩,⟨385,437⟩,⟨1458,1860⟩⟩,⟨-16,25⟩,⟨⟨5484,7791⟩,⟨385,437⟩,⟨1458,1860⟩⟩,⟨-11,5⟩⟩,⟨⟨⟨7559,2276⟩,⟨365,41⟩,⟨1475,735⟩⟩,⟨-83,-42⟩,⟨⟨7559,2276⟩,⟨365,41⟩,⟨1475,735⟩⟩,⟨-44,-26⟩⟩,⟨⟨⟨933,1044⟩,⟨74,55⟩,⟨-145,447⟩⟩,⟨-81,-70⟩,⟨⟨933,1044⟩,⟨74,55⟩,⟨-145,447⟩⟩,⟨6,-15⟩⟩,⟨⟨⟨97,302⟩,⟨-20,-3⟩,⟨52,-57⟩⟩,⟨3,8⟩,⟨⟨97,302⟩,⟨-20,-3⟩,⟨52,-57⟩⟩,⟨0,-3⟩⟩,⟨⟨⟨11130,14073⟩,⟨-1599,-2793⟩,⟨1177,9800⟩⟩,⟨-531,-206⟩,⟨⟨11130,14073⟩,⟨-1599,-2793⟩,⟨1177,9800⟩⟩,⟨-174,-190⟩⟩,⟨⟨⟨11092,-1849⟩,⟨766,-148⟩,⟨3081,-861⟩⟩,⟨20,81⟩,⟨⟨11092,-1849⟩,⟨766,-148⟩,⟨3081,-861⟩⟩,⟨17,32⟩⟩,⟨⟨⟨-2693,-2680⟩,⟨21,257⟩,⟨673,-420⟩⟩,⟨10,51⟩,⟨⟨-2693,-2680⟩,⟨21,257⟩,⟨673,-420⟩⟩,⟨29,-10⟩⟩,⟨⟨⟨8485,3722⟩,⟨527,178⟩,⟨2168,798⟩⟩,⟨79,-6⟩,⟨⟨8485,3722⟩,⟨527,178⟩,⟨2168,798⟩⟩,⟨28,34⟩⟩,⟨⟨⟨-965,4362⟩,⟨210,-121⟩,⟨-817,-604⟩⟩,⟨-65,-54⟩,⟨⟨-965,4362⟩,⟨210,-121⟩,⟨-817,-604⟩⟩,⟨35,17⟩⟩,⟨⟨⟨-1379,2540⟩,⟨3,-29⟩,⟨294,-557⟩⟩,⟨-20,73⟩,⟨⟨-1379,2540⟩,⟨3,-29⟩,⟨294,-557⟩⟩,⟨-11,43⟩⟩,⟨⟨⟨-23537,-17742⟩,⟨1516,-1072⟩,⟨-370,8410⟩⟩,⟨-173,182⟩,⟨⟨-23537,-17742⟩,⟨1516,-1072⟩,⟨-370,8410⟩⟩,⟨-108,100⟩⟩,⟨⟨⟨5883,-434⟩,⟨377,-52⟩,⟨1543,-230⟩⟩,⟨-7,42⟩,⟨⟨5883,-434⟩,⟨377,-52⟩,⟨1543,-230⟩⟩,⟨-22,-2⟩⟩,⟨⟨⟨-4565,-9196⟩,⟨-8,-69⟩,⟨-2305,-173⟩⟩,⟨77,-2⟩,⟨⟨-4565,-9196⟩,⟨-8,-69⟩,⟨-2305,-173⟩⟩,⟨23,3⟩⟩,⟨⟨⟨-62,15⟩,⟨2,4⟩,⟨-1,14⟩⟩,⟨13,-10⟩,⟨⟨-62,15⟩,⟨2,4⟩,⟨-1,14⟩⟩,⟨-2,8⟩⟩,⟨⟨⟨-3226,20495⟩,⟨867,-59⟩,⟨-3504,-455⟩⟩,⟨-291,86⟩,⟨⟨-3226,20495⟩,⟨867,-59⟩,⟨-3504,-455⟩⟩,⟨164,-38⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre0 : ∀ i, prepared (1 : Cb (⟨1,0⟩:G) ⟨65,11⟩) ⟨65,11⟩ ⟨832752700,925710676⟩ (picked vs0 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject0 : ∀ i j, Arrives (picked vs0 i).w (picked vs0 j) → i=j := by
  apply injectTags _ (⟨32,2,24⟩ : Place 41) (⟨10,9,98⟩ : Place 101) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc0 : ∀ i : Fin 25, (test left ⟨65,11⟩ ⟨832752700,925710676⟩ (picked vs0 i).w && test right ⟨65,11⟩ ⟨832752700,925710676⟩ (picked vs0 i).w) = true → i.val ∈ [19] := by decide +kernel
def vs1 : List (Rep ⟨1,0⟩ ⟨65,11⟩) := [⟨⟨⟨11873,40792⟩,⟨1601,-1996⟩,⟨-10410,-2235⟩⟩,⟨-87,-42⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨-12,23⟩⟩,⟨⟨⟨-25221,59528⟩,⟨2997,-629⟩,⟨-6825,-13207⟩⟩,⟨-159,66⟩,⟨⟨1,-1⟩,⟨1,0⟩,⟨0,0⟩⟩,⟨57,-52⟩⟩,⟨⟨⟨-1389,-1750⟩,⟨-32,88⟩,⟨367,-146⟩⟩,⟨-60,-39⟩,⟨⟨1,-1⟩,⟨-1,1⟩,⟨0,0⟩⟩,⟨0,-17⟩⟩,⟨⟨⟨-28368,10669⟩,⟨695,-2088⟩,⟨8007,6312⟩⟩,⟨-108,-237⟩,⟨⟨-1,1⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨89,45⟩⟩,⟨⟨⟨136236,-43889⟩,⟨7971,-3609⟩,⟨32998,-12718⟩⟩,⟨-108,-87⟩,⟨⟨-1,1⟩,⟨1,1⟩,⟨0,0⟩⟩,⟨23,-57⟩⟩,⟨⟨⟨21596,23093⟩,⟨-2594,145⟩,⟨2264,-11284⟩⟩,⟨-90,-69⟩,⟨⟨0,1⟩,⟨1,-1⟩,⟨0,0⟩⟩,⟨14,-30⟩⟩,⟨⟨⟨-472919,297518⟩,⟨31288,12246⟩,⟨-12838,-137632⟩⟩,⟨417,-570⟩,⟨⟨-1,0⟩,⟨1,-1⟩,⟨0,0⟩⟩,⟨-78,-299⟩⟩,⟨⟨⟨65321,-69260⟩,⟨2800,-5460⟩,⟨10953,-17404⟩⟩,⟨210,63⟩,⟨⟨1,0⟩,⟨1,0⟩,⟨0,0⟩⟩,⟨-107,-138⟩⟩,⟨⟨⟨2778,-71021⟩,⟨3915,1886⟩,⟨-15078,9106⟩⟩,⟨78,15⟩,⟨⟨-1,1⟩,⟨-1,0⟩,⟨0,0⟩⟩,⟨12,29⟩⟩,⟨⟨⟨-6917,40⟩,⟨-314,49⟩,⟨-1423,577⟩⟩,⟨-87,90⟩,⟨⟨0,-1⟩,⟨-1,-1⟩,⟨0,0⟩⟩,⟨-14,27⟩⟩,⟨⟨⟨836,-4287⟩,⟨484,-251⟩,⟨1302,-2804⟩⟩,⟨-72,-183⟩,⟨⟨-1,-1⟩,⟨-1,0⟩,⟨0,0⟩⟩,⟨38,54⟩⟩,⟨⟨⟨12338,-3597⟩,⟨-1295,-267⟩,⟨2162,2430⟩⟩,⟨-30,-87⟩,⟨⟨-1,-1⟩,⟨0,-1⟩,⟨0,0⟩⟩,⟨51,-53⟩⟩,⟨⟨⟨-109047,-8326⟩,⟨-3263,1500⟩,⟨-19230,-14520⟩⟩,⟨315,894⟩,⟨⟨1,-1⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨131,81⟩⟩,⟨⟨⟨4511,5996⟩,⟨309,-518⟩,⟨-2561,600⟩⟩,⟨9,24⟩,⟨⟨0,1⟩,⟨0,1⟩,⟨0,0⟩⟩,⟨-1,-12⟩⟩,⟨⟨⟨-4932,-3959⟩,⟨16,-383⟩,⟨-15,8⟩⟩,⟨-30,-9⟩,⟨⟨-1,1⟩,⟨1,0⟩,⟨0,0⟩⟩,⟨-11,12⟩⟩,⟨⟨⟨-3206,19991⟩,⟨-44,1233⟩,⟨-505,4925⟩⟩,⟨48,15⟩,⟨⟨-1,0⟩,⟨1,-1⟩,⟨0,0⟩⟩,⟨-18,-2⟩⟩,⟨⟨⟨-29138,47065⟩,⟨2737,-584⟩,⟨-4621,-10298⟩⟩,⟨66,-81⟩,⟨⟨0,-1⟩,⟨-1,-1⟩,⟨0,0⟩⟩,⟨7,0⟩⟩,⟨⟨⟨29980,6691⟩,⟨-594,-1295⟩,⟨-3014,6263⟩⟩,⟨60,87⟩,⟨⟨0,-1⟩,⟨1,1⟩,⟨0,0⟩⟩,⟨-3,-49⟩⟩,⟨⟨⟨61374,-1793⟩,⟨-1074,125⟩,⟨3942,-17237⟩⟩,⟨-336,-219⟩,⟨⟨-1,1⟩,⟨-1,0⟩,⟨0,0⟩⟩,⟨75,386⟩⟩,⟨⟨⟨-17812,1149⟩,⟨566,839⟩,⟨1865,-3038⟩⟩,⟨210,87⟩,⟨⟨-1,-1⟩,⟨-1,-1⟩,⟨0,0⟩⟩,⟨78,-71⟩⟩,⟨⟨⟨-50483,-19174⟩,⟨1040,3000⟩,⟨9096,-7676⟩⟩,⟨-111,-306⟩,⟨⟨-1,0⟩,⟨-1,0⟩,⟨0,0⟩⟩,⟨52,153⟩⟩,⟨⟨⟨76310,23163⟩,⟨-1639,-3758⟩,⟨-12656,11493⟩⟩,⟨-414,165⟩,⟨⟨-1,-1⟩,⟨0,1⟩,⟨0,0⟩⟩,⟨161,69⟩⟩,⟨⟨⟨41511,-129554⟩,⟨2400,-7938⟩,⟨10972,-34621⟩⟩,⟨-18,-267⟩,⟨⟨-1,1⟩,⟨1,1⟩,⟨0,0⟩⟩,⟨-7,45⟩⟩,⟨⟨⟨1763,9718⟩,⟨281,-1403⟩,⟨-2020,3218⟩⟩,⟨27,42⟩,⟨⟨1,0⟩,⟨1,-1⟩,⟨0,0⟩⟩,⟨-1,21⟩⟩,⟨⟨⟨-4838,-155⟩,⟨59,196⟩,⟨1050,-819⟩⟩,⟨-84,-51⟩,⟨⟨0,-1⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨-9,-26⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre1 : ∀ i, prepared (obj ⟨1,0⟩ ⟨65,11⟩ ⟨2,1⟩ ⟨832752700,925710676⟩) ⟨65,11⟩ ⟨832752700,925710676⟩ (picked vs1 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject1 : ∀ i j, Arrives (picked vs1 i).w (picked vs1 j) → i=j := by
  apply injectTags _ (⟨32,2,24⟩ : Place 41) (⟨10,9,98⟩ : Place 101) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc1 : ∀ i : Fin 25, (test left ⟨65,11⟩ ⟨832752700,925710676⟩ (picked vs1 i).w && test right ⟨65,11⟩ ⟨832752700,925710676⟩ (picked vs1 i).w) = true → i.val ∈ [14, 16] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut19 : Reject ⟨65,11⟩ ⟨832752700,925710676⟩ (3*(picked vs0 ⟨19,by decide⟩).t) (picked vs0 ⟨19,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨832752700,925710676⟩ ⟨832752700,925710676⟩ ⟨1,0⟩ _ ⟨⟨-272064508,489366951⟩,⟨-129493240,-100021653⟩,⟨-18123782,-119707829⟩⟩ 157703
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨5,4⟩:G)^5*(⟨7,2⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨5,4⟩:G)^5*(⟨7,2⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=41) (n:=7) (j:=1596985045824) (m:=(⟨5,4⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,4⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-1000,-1619⟩ (by decide))) (loses (oddOk (p:=53) (n:=7) (j:=12451938082272) (m:=(⟨7,2⟩:G)^5) (by decide) (by decide) (by decide) ⟨7,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨9187,3463⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨-786,-629⟩,⟨-103,-261⟩,⟨-471,-8⟩⟩ ⟨⟨-126,-899⟩,⟨49,-446⟩,⟨319,183⟩⟩ ⟨⟨378,521⟩,⟨-633,-1026⟩,⟨-395,-201⟩⟩ ⟨210,-369⟩ ⟨352,-158⟩ ⟨-39,392⟩ (by decide +kernel))
  case hb => exact cpCert ⟨490338125,400427492⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut39 : Reject ⟨65,11⟩ ⟨832752700,925710676⟩ (3*(picked vs1 ⟨14,by decide⟩).t) (picked vs1 ⟨14,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨832752700,925710676⟩ ⟨832752700,925710676⟩ ⟨1,0⟩ _ ⟨⟨-636443863,213744916⟩,⟨303699157,-425621977⟩,⟨-516062451,190727632⟩⟩ 219646
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨5,4⟩:G)^5*(⟨7,2⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨5,4⟩:G)^5*(⟨7,2⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=41) (n:=7) (j:=1596985045824) (m:=(⟨5,4⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,4⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-1000,-1619⟩ (by decide))) (loses (oddOk (p:=53) (n:=7) (j:=12451938082272) (m:=(⟨7,2⟩:G)^5) (by decide) (by decide) (by decide) ⟨7,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨9187,3463⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨618,325⟩,⟨300,362⟩,⟨-168,69⟩⟩ ⟨⟨321,348⟩,⟨-181,-172⟩,⟨-692,-453⟩⟩ ⟨⟨-982,642⟩,⟨786,-454⟩,⟨-818,250⟩⟩ ⟨-173,0⟩ ⟨4,-36⟩ ⟨-334,-1281⟩ (by decide +kernel))
  case hb => exact cpCert ⟨-154034543,409794480⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut41 : Reject ⟨65,11⟩ ⟨832752700,925710676⟩ (3*(picked vs1 ⟨16,by decide⟩).t) (picked vs1 ⟨16,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨832752700,925710676⟩ ⟨832752700,925710676⟩ ⟨1,0⟩ _ ⟨⟨-8617891,105816486⟩,⟨-536272574,14717836⟩,⟨-103306209,-477989404⟩⟩ 417496
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨5,4⟩:G)^5*(⟨7,2⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨5,4⟩:G)^5*(⟨7,2⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=41) (n:=7) (j:=1596985045824) (m:=(⟨5,4⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,4⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-1000,-1619⟩ (by decide))) (loses (oddOk (p:=53) (n:=7) (j:=12451938082272) (m:=(⟨7,2⟩:G)^5) (by decide) (by decide) (by decide) ⟨7,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨9187,3463⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨234,257⟩,⟨819,-337⟩,⟨686,119⟩⟩ ⟨⟨-161,547⟩,⟨-1059,-334⟩,⟨307,-135⟩⟩ ⟨⟨937,390⟩,⟨547,68⟩,⟨-389,168⟩⟩ ⟨-331,218⟩ ⟨231,-246⟩ ⟨21,260⟩ (by decide +kernel))
  case hb => exact cpCert ⟨-508146675,-508603364⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny0 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨1,0⟩:G) ⟨65,11⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (1 : Cb (⟨1,0⟩:G) ⟨65,11⟩) ⟨65,11⟩ ⟨832752700,925710676⟩ := by
  apply noExit φ S _ _ _ vs0 [19] inject0 pre0 loc0
  intro i hi
  simp at hi
  · obtain rfl : i = ⟨19,by decide⟩ := Fin.ext hi
    exact cut19
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny1 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨1,0⟩:G) ⟨65,11⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (obj ⟨1,0⟩ ⟨65,11⟩ ⟨2,1⟩ ⟨832752700,925710676⟩) ⟨65,11⟩ ⟨832752700,925710676⟩ := by
  apply noExit φ S _ _ _ vs1 [14, 16] inject1 pre1 loc1
  intro i hi
  simp at hi
  rcases hi with hi|hi
  · obtain rfl : i = ⟨14,by decide⟩ := Fin.ext hi
    exact cut39
  · obtain rfl : i = ⟨16,by decide⟩ := Fin.ext hi
    exact cut41
end F102
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma done102 (clh : Squarefree ((⟨1,0⟩:G)*⟨65,11⟩) → Short ⟨1,0⟩ ⟨65,11⟩) : ¬ bad ⟨65,11⟩ := by
  have he : Squarefree (⟨1,0⟩:G) := (by exact IsUnit.squarefree (Zsqrtd.norm_eq_one_iff.mp (by decide)))
  have hf : Squarefree (⟨65,11⟩:G) := (sfTwo ⟨1,-1⟩ ⟨27,38⟩ (by decide) (cp (by decide)) (by decide) (sfTwo ⟨5,4⟩ ⟨7,2⟩ (by decide) (cp (by decide)) (by decide) (sfPrime (by decide))))
  have hp : IsCoprime (⟨1,0⟩:G) ⟨65,11⟩ := (cp (by decide))
  have hh := clh (squarefree_mul_iff.mpr ⟨hp.isRelPrime,he,hf⟩)
  obtain ⟨K,_,_,φ,S⟩ := construct (by decide) he hf hp
    (lower hh (mul_ne_zero he.ne_zero hf.ne_zero))
  apply splitCase (e:=⟨1,0⟩) (f:=⟨65,11⟩) _ ⟨1,0⟩ ⟨2,1⟩ (by decide) (by decide)
    (by unfold multiple;decide)
  · exact F102.deny0 φ S
  · right; right; exact F102.deny1 φ S
namespace F103
def vs0 : List (Rep ⟨1,0⟩ ⟨-1,1⟩) := [⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨0,1⟩,⟨0,0⟩,⟨0,1⟩⟩,⟨1,0⟩,⟨⟨0,1⟩,⟨0,0⟩,⟨0,1⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-1,0⟩,⟨-1,0⟩,⟨-2,0⟩⟩,⟨1,0⟩,⟨⟨-1,0⟩,⟨-1,0⟩,⟨-2,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨3,-2⟩,⟨3,0⟩,⟨-3,1⟩⟩,⟨1,0⟩,⟨⟨3,-2⟩,⟨3,0⟩,⟨-3,1⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-1,0⟩,⟨-1,0⟩,⟨1,0⟩⟩,⟨1,0⟩,⟨⟨-1,0⟩,⟨-1,0⟩,⟨1,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨0,-1⟩,⟨0,0⟩,⟨-1,0⟩⟩,⟨1,0⟩,⟨⟨0,-1⟩,⟨0,0⟩,⟨-1,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨1,0⟩,⟨0,-1⟩,⟨1,-1⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,-1⟩,⟨1,-1⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-1,2⟩,⟨2,1⟩,⟨1,2⟩⟩,⟨1,0⟩,⟨⟨-1,2⟩,⟨2,1⟩,⟨1,2⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-3,-4⟩,⟨-3,3⟩,⟨-4,0⟩⟩,⟨1,0⟩,⟨⟨-3,-4⟩,⟨-3,3⟩,⟨-4,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-1,2⟩,⟨-1,1⟩,⟨1,-1⟩⟩,⟨1,0⟩,⟨⟨-1,2⟩,⟨-1,1⟩,⟨1,-1⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-1,0⟩,⟨1,0⟩,⟨0,2⟩⟩,⟨1,0⟩,⟨⟨-1,0⟩,⟨1,0⟩,⟨0,2⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-1,-2⟩,⟨-2,1⟩,⟨-2,-1⟩⟩,⟨1,0⟩,⟨⟨-1,-2⟩,⟨-2,1⟩,⟨-2,-1⟩⟩,⟨0,0⟩⟩,⟨⟨⟨5,0⟩,⟨0,-4⟩,⟨3,-3⟩⟩,⟨1,0⟩,⟨⟨5,0⟩,⟨0,-4⟩,⟨3,-3⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-4,-3⟩,⟨3,0⟩,⟨2,-3⟩⟩,⟨0,-1⟩,⟨⟨-4,-3⟩,⟨3,0⟩,⟨2,-3⟩⟩,⟨0,0⟩⟩,⟨⟨⟨2,3⟩,⟨0,2⟩,⟨0,-3⟩⟩,⟨1,0⟩,⟨⟨2,3⟩,⟨0,2⟩,⟨0,-3⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-2,3⟩,⟨0,-3⟩,⟨-3,-1⟩⟩,⟨0,-1⟩,⟨⟨-2,3⟩,⟨0,-3⟩,⟨-3,-1⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-1,-6⟩,⟨3,4⟩,⟨5,-2⟩⟩,⟨-1,0⟩,⟨⟨-1,-6⟩,⟨3,4⟩,⟨5,-2⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-3,-4⟩,⟨0,-3⟩,⟨2,3⟩⟩,⟨1,0⟩,⟨⟨-3,-4⟩,⟨0,-3⟩,⟨2,3⟩⟩,⟨0,0⟩⟩,⟨⟨⟨1,0⟩,⟨0,2⟩,⟨1,-1⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,2⟩,⟨1,-1⟩⟩,⟨0,0⟩⟩,⟨⟨⟨2,-1⟩,⟨-1,1⟩,⟨1,2⟩⟩,⟨1,0⟩,⟨⟨2,-1⟩,⟨-1,1⟩,⟨1,2⟩⟩,⟨0,0⟩⟩,⟨⟨⟨1,0⟩,⟨-1,0⟩,⟨0,1⟩⟩,⟨-1,0⟩,⟨⟨1,0⟩,⟨-1,0⟩,⟨0,1⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-1,-2⟩,⟨1,1⟩,⟨1,-1⟩⟩,⟨1,0⟩,⟨⟨-1,-2⟩,⟨1,1⟩,⟨1,-1⟩⟩,⟨0,0⟩⟩,⟨⟨⟨2,-3⟩,⟨0,2⟩,⟨3,0⟩⟩,⟨1,0⟩,⟨⟨2,-3⟩,⟨0,2⟩,⟨3,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨2,1⟩,⟨1,1⟩,⟨-2,-1⟩⟩,⟨1,0⟩,⟨⟨2,1⟩,⟨1,1⟩,⟨-2,-1⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-1,0⟩,⟨0,-1⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨-1,0⟩,⟨0,-1⟩,⟨0,0⟩⟩,⟨0,0⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre0 : ∀ i, prepared (1 : Cb (⟨1,0⟩:G) ⟨-1,1⟩) ⟨55,37⟩ ⟨-3535499516,16257722860⟩ (picked vs0 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject0 : ∀ i j, Arrives (picked vs0 i).w (picked vs0 j) → i=j := by
  apply injectTags _ (⟨9,4,2⟩ : Place 41) (⟨32,37,23⟩ : Place 41) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc0 : ∀ i : Fin 25, (test left ⟨55,37⟩ ⟨-3535499516,16257722860⟩ (picked vs0 i).w && test right ⟨55,37⟩ ⟨-3535499516,16257722860⟩ (picked vs0 i).w) = true → i.val ∈ [8] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut8 : Reject ⟨55,37⟩ ⟨-3535499516,16257722860⟩ (3*(picked vs0 ⟨8,by decide⟩).t) (picked vs0 ⟨8,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨3535499516,-16257722860⟩ ⟨3535499516,-16257722860⟩ ⟨1,0⟩ _ ⟨⟨-7499569935,-2746431144⟩,⟨2680142491,1171606285⟩,⟨-5436347870,4524684206⟩⟩ 15157
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨3,-2⟩:G)^17) ((⟨1,-1⟩:G)^5*(⟨3,-2⟩:G)^17) (by decide) (by decide) (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses goodTh) (cpCert ⟨729022559,-905623319⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨-266,640⟩,⟨557,787⟩,⟨-2015,-468⟩⟩ ⟨⟨2721,507⟩,⟨-287,770⟩,⟨1029,594⟩⟩ ⟨⟨1863,-203⟩,⟨-235,-826⟩,⟨-1694,-1376⟩⟩ ⟨685,921⟩ ⟨107,-1805⟩ ⟨384,-7⟩ (by decide +kernel))
  case hb => exact cpCert ⟨1,0⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny0 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨1,0⟩:G) ⟨-1,1⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (1 : Cb (⟨1,0⟩:G) ⟨-1,1⟩) ⟨55,37⟩ ⟨-3535499516,16257722860⟩ := by
  apply noExit φ S _ _ _ vs0 [8] inject0 pre0 loc0
  intro i hi
  simp at hi
  · obtain rfl : i = ⟨8,by decide⟩ := Fin.ext hi
    exact cut8
end F103
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma done103 (clh : Squarefree ((⟨1,0⟩:G)*⟨-1,1⟩) → Short ⟨1,0⟩ ⟨-1,1⟩) : ¬ bad ⟨55,37⟩ := by
  have he : Squarefree (⟨1,0⟩:G) := (by exact IsUnit.squarefree (Zsqrtd.norm_eq_one_iff.mp (by decide)))
  have hf : Squarefree (⟨-1,1⟩:G) := (sfPrime (by decide))
  have hp : IsCoprime (⟨1,0⟩:G) ⟨-1,1⟩ := (cp (by decide))
  have hh := clh (squarefree_mul_iff.mpr ⟨hp.isRelPrime,he,hf⟩)
  obtain ⟨K,_,_,φ,S⟩ := construct (by decide) he hf hp
    (lower hh (mul_ne_zero he.ne_zero hf.ne_zero))
  apply splitCase (e:=⟨1,0⟩) (f:=⟨-1,1⟩) _ ⟨5,-12⟩ ⟨1,2⟩ (by decide) (by decide)
    (by unfold multiple;decide)
  · exact F103.deny0 φ S
  · right;left;unfold multiple;decide
namespace F104
def vs0 : List (Rep ⟨3,-2⟩ ⟨1,5⟩) := [⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨77,156⟩,⟨-5,-38⟩,⟨-43,0⟩⟩,⟨-1,0⟩,⟨⟨77,156⟩,⟨-5,-38⟩,⟨-43,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨1,-42⟩,⟨-9,-22⟩,⟨-11,-16⟩⟩,⟨13,-8⟩,⟨⟨1,-42⟩,⟨-9,-22⟩,⟨-11,-16⟩⟩,⟨4,-3⟩⟩,⟨⟨⟨-1186,-1907⟩,⟨314,-290⟩,⟨-275,446⟩⟩,⟨13,18⟩,⟨⟨-1186,-1907⟩,⟨314,-290⟩,⟨-275,446⟩⟩,⟨6,11⟩⟩,⟨⟨⟨40,-13⟩,⟨4,8⟩,⟨-8,-7⟩⟩,⟨1,0⟩,⟨⟨40,-13⟩,⟨4,8⟩,⟨-8,-7⟩⟩,⟨0,0⟩⟩,⟨⟨⟨21,-110⟩,⟨-14,21⟩,⟨20,17⟩⟩,⟨-1,0⟩,⟨⟨21,-110⟩,⟨-14,21⟩,⟨20,17⟩⟩,⟨0,0⟩⟩,⟨⟨⟨49,-324⟩,⟨-72,-43⟩,⟨1,-118⟩⟩,⟨-5,-26⟩,⟨⟨49,-324⟩,⟨-72,-43⟩,⟨1,-118⟩⟩,⟨4,4⟩⟩,⟨⟨⟨236,-837⟩,⟨205,-2⟩,⟨-188,84⟩⟩,⟨-12,-13⟩,⟨⟨236,-837⟩,⟨205,-2⟩,⟨-188,84⟩⟩,⟨2,-11⟩⟩,⟨⟨⟨86,7⟩,⟨15,-11⟩,⟨21,0⟩⟩,⟨-1,0⟩,⟨⟨86,7⟩,⟨15,-11⟩,⟨21,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-5,20⟩,⟨2,4⟩,⟨-1,5⟩⟩,⟨-1,0⟩,⟨⟨-5,20⟩,⟨2,4⟩,⟨-1,5⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-932,521⟩,⟨-390,-330⟩,⟨404,-60⟩⟩,⟨-52,-57⟩,⟨⟨-932,521⟩,⟨-390,-330⟩,⟨404,-60⟩⟩,⟨11,22⟩⟩,⟨⟨⟨-460,-115⟩,⟨54,-145⟩,⟨76,168⟩⟩,⟨26,-1⟩,⟨⟨-460,-115⟩,⟨54,-145⟩,⟨76,168⟩⟩,⟨-10,-13⟩⟩,⟨⟨⟨-4961,-1714⟩,⟨-1070,436⟩,⟨-1251,-342⟩⟩,⟨0,-1⟩,⟨⟨-4961,-1714⟩,⟨-1070,436⟩,⟨-1251,-342⟩⟩,⟨0,0⟩⟩,⟨⟨⟨1103,616⟩,⟨272,-58⟩,⟨282,134⟩⟩,⟨-1,0⟩,⟨⟨1103,616⟩,⟨272,-58⟩,⟨282,134⟩⟩,⟨0,0⟩⟩,⟨⟨⟨402,287⟩,⟨-97,98⟩,⟨52,-90⟩⟩,⟨-24,-11⟩,⟨⟨402,287⟩,⟨-97,98⟩,⟨52,-90⟩⟩,⟨-10,8⟩⟩,⟨⟨⟨-135,80⟩,⟨29,-98⟩,⟨-60,46⟩⟩,⟨-13,12⟩,⟨⟨-135,80⟩,⟨29,-98⟩,⟨-60,46⟩⟩,⟨-7,4⟩⟩,⟨⟨⟨-2609,958⟩,⟨-422,-293⟩,⟨799,109⟩⟩,⟨-63,80⟩,⟨⟨-2609,958⟩,⟨-422,-293⟩,⟨799,109⟩⟩,⟨-13,-13⟩⟩,⟨⟨⟨161,-488⟩,⟨112,14⟩,⟨-122,34⟩⟩,⟨1,0⟩,⟨⟨161,-488⟩,⟨112,14⟩,⟨-122,34⟩⟩,⟨0,0⟩⟩,⟨⟨⟨411,-110⟩,⟨-95,-6⟩,⟨-19,104⟩⟩,⟨-1,0⟩,⟨⟨411,-110⟩,⟨-95,-6⟩,⟨-19,104⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-451,-198⟩,⟨75,63⟩,⟨16,-90⟩⟩,⟨-31,26⟩,⟨⟨-451,-198⟩,⟨75,63⟩,⟨16,-90⟩⟩,⟨-12,11⟩⟩,⟨⟨⟨1295,1012⟩,⟨-163,323⟩,⟨30,-405⟩⟩,⟨0,1⟩,⟨⟨1295,1012⟩,⟨-163,323⟩,⟨30,-405⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-11,8⟩,⟨-2,-2⟩,⟨3,1⟩⟩,⟨1,0⟩,⟨⟨-11,8⟩,⟨-2,-2⟩,⟨3,1⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-249,-112⟩,⟨44,41⟩,⟨52,-43⟩⟩,⟨-1,0⟩,⟨⟨-249,-112⟩,⟨44,41⟩,⟨52,-43⟩⟩,⟨0,0⟩⟩,⟨⟨⟨303,152⟩,⟨-84,21⟩,⟨4,50⟩⟩,⟨-37,2⟩,⟨⟨303,152⟩,⟨-84,21⟩,⟨4,50⟩⟩,⟨11,13⟩⟩,⟨⟨⟨176,119⟩,⟨-8,-23⟩,⟨-15,35⟩⟩,⟨12,13⟩,⟨⟨176,119⟩,⟨-8,-23⟩,⟨-15,35⟩⟩,⟨-6,3⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre0 : ∀ i, prepared (1 : Cb (⟨3,-2⟩:G) ⟨1,5⟩) ⟨65,13⟩ ⟨4252047436,1792602604⟩ (picked vs0 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject0 : ∀ i j, Arrives (picked vs0 i).w (picked vs0 j) → i=j := by
  apply injectTags _ (⟨32,31,35⟩ : Place 41) (⟨177,92,219⟩ : Place 241) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc0 : ∀ i : Fin 25, (test left ⟨65,13⟩ ⟨4252047436,1792602604⟩ (picked vs0 i).w && test right ⟨65,13⟩ ⟨4252047436,1792602604⟩ (picked vs0 i).w) = true → i.val ∈ [8] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut8 : Reject ⟨65,13⟩ ⟨4252047436,1792602604⟩ (3*(picked vs0 ⟨8,by decide⟩).t) (picked vs0 ⟨8,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨1792602604,-4252047436⟩ ⟨1792602604,-4252047436⟩ ⟨1,0⟩ _ ⟨⟨1622984211,772294290⟩,⟨1213934049,1074039362⟩,⟨301903157,441772282⟩⟩ 24278
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨3,2⟩:G)^5*(⟨3,-2⟩:G)^11) ((⟨1,-1⟩:G)^5*(⟨3,2⟩:G)^5*(⟨3,-2⟩:G)^11) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=13) (n:=7) (j:=163146144) (m:=(⟨3,2⟩:G)^5) (by decide) (by decide) (by decide) ⟨3,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-29,239⟩ (by decide))) (loses (oddOk (p:=13) (n:=11) (j:=4659617024496) (m:=(⟨3,-2⟩:G)^11) (by decide) (by decide) (by decide) ⟨3,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨731554,583270⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨-221,-216⟩,⟨301,656⟩,⟨-714,776⟩⟩ ⟨⟨868,893⟩,⟨459,427⟩,⟨-931,-30⟩⟩ ⟨⟨-1001,-58⟩,⟨671,-1581⟩,⟨-1196,299⟩⟩ ⟨-195,-174⟩ ⟨-495,338⟩ ⟨537,-123⟩ (by decide +kernel))
  case hb => exact cpCert ⟨-1420938311,1082833432⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny0 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨3,-2⟩:G) ⟨1,5⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (1 : Cb (⟨3,-2⟩:G) ⟨1,5⟩) ⟨65,13⟩ ⟨4252047436,1792602604⟩ := by
  apply noExit φ S _ _ _ vs0 [8] inject0 pre0 loc0
  intro i hi
  simp at hi
  · obtain rfl : i = ⟨8,by decide⟩ := Fin.ext hi
    exact cut8
end F104
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma done104 (clh : Squarefree ((⟨3,-2⟩:G)*⟨1,5⟩) → Short ⟨3,-2⟩ ⟨1,5⟩) : ¬ bad ⟨65,13⟩ := by
  have he : Squarefree (⟨3,-2⟩:G) := (sfPrime (by decide))
  have hf : Squarefree (⟨1,5⟩:G) := (sfTwo ⟨1,-1⟩ ⟨-2,3⟩ (by decide) (cp (by decide)) (by decide) (sfPrime (by decide)))
  have hp : IsCoprime (⟨3,-2⟩:G) ⟨1,5⟩ := (cpCert ⟨1,2⟩ (by decide))
  have hh := clh (squarefree_mul_iff.mpr ⟨hp.isRelPrime,he,hf⟩)
  obtain ⟨K,_,_,φ,S⟩ := construct (by decide) he hf hp
    (lower hh (mul_ne_zero he.ne_zero hf.ne_zero))
  apply splitCase (e:=⟨3,-2⟩) (f:=⟨1,5⟩) _ ⟨3,-2⟩ ⟨2,2⟩ (by decide) (by decide)
    (by unfold multiple;decide)
  · exact F104.deny0 φ S
  · right;left;unfold multiple;decide
namespace F105
def vs0 : List (Rep ⟨1,0⟩ ⟨47,47⟩) := [⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-13834,44537⟩,⟨1873,-1915⟩,⟨-8815,-5702⟩⟩,⟨105,224⟩,⟨⟨-13834,44537⟩,⟨1873,-1915⟩,⟨-8815,-5702⟩⟩,⟨-118,-10⟩⟩,⟨⟨⟨-340,467⟩,⟨-31,-13⟩,⟨108,-24⟩⟩,⟨0,-7⟩,⟨⟨-340,467⟩,⟨-31,-13⟩,⟨108,-24⟩⟩,⟨2,0⟩⟩,⟨⟨⟨242,119⟩,⟨-2,-12⟩,⟨-21,34⟩⟩,⟨-13,-10⟩,⟨⟨242,119⟩,⟨-2,-12⟩,⟨-21,34⟩⟩,⟨8,1⟩⟩,⟨⟨⟨-13302,-1507⟩,⟨-742,327⟩,⟨-3248,477⟩⟩,⟨4,-25⟩,⟨⟨-13302,-1507⟩,⟨-742,327⟩,⟨-3248,477⟩⟩,⟨-4,4⟩⟩,⟨⟨⟨4411,-46288⟩,⟨239,-1340⟩,⟨-322,16185⟩⟩,⟨295,-222⟩,⟨⟨4411,-46288⟩,⟨239,-1340⟩,⟨-322,16185⟩⟩,⟨-5,-42⟩⟩,⟨⟨⟨-1433,-840⟩,⟨50,88⟩,⟨292,-288⟩⟩,⟨-1,0⟩,⟨⟨-1433,-840⟩,⟨50,88⟩,⟨292,-288⟩⟩,⟨0,0⟩⟩,⟨⟨⟨5643,3380⟩,⟨-146,-346⟩,⟨-987,878⟩⟩,⟨4,109⟩,⟨⟨5643,3380⟩,⟨-146,-346⟩,⟨-987,878⟩⟩,⟨14,11⟩⟩,⟨⟨⟨467,-340⟩,⟨13,31⟩,⟨-108,-24⟩⟩,⟨7,0⟩,⟨⟨467,-340⟩,⟨13,31⟩,⟨-108,-24⟩⟩,⟨-2,0⟩⟩,⟨⟨⟨984,3067⟩,⟨-195,46⟩,⟨379,-644⟩⟩,⟨0,-31⟩,⟨⟨984,3067⟩,⟨-195,46⟩,⟨379,-644⟩⟩,⟨-16,-3⟩⟩,⟨⟨⟨-219,4682⟩,⟨154,-240⟩,⟨-1100,-351⟩⟩,⟨10,13⟩,⟨⟨-219,4682⟩,⟨154,-240⟩,⟨-1100,-351⟩⟩,⟨-3,-4⟩⟩,⟨⟨⟨1507,13302⟩,⟨327,-742⟩,⟨-3248,-477⟩⟩,⟨-25,4⟩,⟨⟨1507,13302⟩,⟨327,-742⟩,⟨-3248,-477⟩⟩,⟨4,4⟩⟩,⟨⟨⟨6,23⟩,⟨1,1⟩,⟨3,5⟩⟩,⟨0,-1⟩,⟨⟨6,23⟩,⟨1,1⟩,⟨3,5⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-3380,-5643⟩,⟨-346,-146⟩,⟨-987,-878⟩⟩,⟨109,4⟩,⟨⟨-3380,-5643⟩,⟨-346,-146⟩,⟨-987,-878⟩⟩,⟨-14,11⟩⟩,⟨⟨⟨3929,-582⟩,⟨-234,-88⟩,⟨-118,973⟩⟩,⟨0,-49⟩,⟨⟨3929,-582⟩,⟨-234,-88⟩,⟨-118,973⟩⟩,⟨-5,-11⟩⟩,⟨⟨⟨-523,0⟩,⟨0,-32⟩,⟨91,91⟩⟩,⟨-7,0⟩,⟨⟨-523,0⟩,⟨0,-32⟩,⟨91,91⟩⟩,⟨2,0⟩⟩,⟨⟨⟨984,-3067⟩,⟨195,46⟩,⟨-644,379⟩⟩,⟨0,31⟩,⟨⟨984,-3067⟩,⟨195,46⟩,⟨-644,379⟩⟩,⟨15,3⟩⟩,⟨⟨⟨-3812,-1861⟩,⟨126,207⟩,⟨613,-758⟩⟩,⟨4,-25⟩,⟨⟨-3812,-1861⟩,⟨126,207⟩,⟨613,-758⟩⟩,⟨-11,8⟩⟩,⟨⟨⟨6,-23⟩,⟨-1,1⟩,⟨5,3⟩⟩,⟨0,1⟩,⟨⟨6,-23⟩,⟨-1,1⟩,⟨5,3⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-34919,17406⟩,⟨-1288,1994⟩,⟨-7198,6437⟩⟩,⟨-4,-109⟩,⟨⟨-34919,17406⟩,⟨-1288,1994⟩,⟨-7198,6437⟩⟩,⟨11,41⟩⟩,⟨⟨⟨36703,-1904⟩,⟨2139,-2096⟩,⟨6697,-4140⟩⟩,⟨61,-460⟩,⟨⟨36703,-1904⟩,⟨2139,-2096⟩,⟨6697,-4140⟩⟩,⟨-149,164⟩⟩,⟨⟨⟨1830,1219⟩,⟨-47,-28⟩,⟨-111,581⟩⟩,⟨-4,51⟩,⟨⟨1830,1219⟩,⟨-47,-28⟩,⟨-111,581⟩⟩,⟨-12,-8⟩⟩,⟨⟨⟨242,-119⟩,⟨2,-12⟩,⟨34,-21⟩⟩,⟨-13,10⟩,⟨⟨242,-119⟩,⟨2,-12⟩,⟨34,-21⟩⟩,⟨8,-1⟩⟩,⟨⟨⟨-3812,1861⟩,⟨-126,207⟩,⟨-758,613⟩⟩,⟨4,25⟩,⟨⟨-3812,1861⟩,⟨-126,207⟩,⟨-758,613⟩⟩,⟨-7,17⟩⟩,⟨⟨⟨-840,-1433⟩,⟨-88,-50⟩,⟨-292,-288⟩⟩,⟨0,1⟩,⟨⟨-840,-1433⟩,⟨-88,-50⟩,⟨-292,-288⟩⟩,⟨0,0⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre0 : ∀ i, prepared (1 : Cb (⟨1,0⟩:G) ⟨47,47⟩) ⟨47,47⟩ ⟨-917380028,-917380028⟩ (picked vs0 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject0 : ∀ i j, Arrives (picked vs0 i).w (picked vs0 j) → i=j := by
  apply injectTags _ (⟨10,22,74⟩ : Place 101) (⟨162,82,25⟩ : Place 181) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc0 : ∀ i : Fin 25, (test left ⟨47,47⟩ ⟨-917380028,-917380028⟩ (picked vs0 i).w && test right ⟨47,47⟩ ⟨-917380028,-917380028⟩ (picked vs0 i).w) = true → i.val ∈ [0, 15] := by decide +kernel
def vs1 : List (Rep ⟨1,0⟩ ⟨47,47⟩) := [⟨⟨⟨16063,-9066⟩,⟨-1112,-69⟩,⟨972,4429⟩⟩,⟨-129,30⟩,⟨⟨1,1⟩,⟨-1,0⟩,⟨0,0⟩⟩,⟨48,-13⟩⟩,⟨⟨⟨-616,-2937⟩,⟨116,33⟩,⟨-798,530⟩⟩,⟨66,-75⟩,⟨⟨-1,-1⟩,⟨1,0⟩,⟨0,0⟩⟩,⟨-84,-10⟩⟩,⟨⟨⟨-6216,1641⟩,⟨122,-169⟩,⟨730,-369⟩⟩,⟨84,105⟩,⟨⟨0,0⟩,⟨0,1⟩,⟨0,0⟩⟩,⟨-12,-64⟩⟩,⟨⟨⟨-1722,-4489⟩,⟨-105,-170⟩,⟨-447,-1411⟩⟩,⟨-84,-105⟩,⟨⟨1,-1⟩,⟨1,0⟩,⟨0,0⟩⟩,⟨-27,116⟩⟩,⟨⟨⟨4033,-20570⟩,⟨731,-87⟩,⟨-3721,-64⟩⟩,⟨-228,183⟩,⟨⟨0,-1⟩,⟨1,-1⟩,⟨0,0⟩⟩,⟨-279,-25⟩⟩,⟨⟨⟨6616,-7873⟩,⟨133,-621⟩,⟨902,-2137⟩⟩,⟨-123,-42⟩,⟨⟨-1,0⟩,⟨1,-1⟩,⟨0,0⟩⟩,⟨48,31⟩⟩,⟨⟨⟨-83568,25383⟩,⟨4692,3238⟩,⟨6697,-3575⟩⟩,⟨-468,-867⟩,⟨⟨0,0⟩,⟨-1,1⟩,⟨0,0⟩⟩,⟨-239,471⟩⟩,⟨⟨⟨-263692,-8801⟩,⟨13600,8465⟩,⟨18791,-62219⟩⟩,⟨180,-111⟩,⟨⟨1,0⟩,⟨-1,-1⟩,⟨0,0⟩⟩,⟨70,-27⟩⟩,⟨⟨⟨-14181,-9468⟩,⟨754,-904⟩,⟨1332,4786⟩⟩,⟨159,96⟩,⟨⟨0,0⟩,⟨-1,0⟩,⟨0,0⟩⟩,⟨60,-35⟩⟩,⟨⟨⟨-73346,110073⟩,⟨-6614,-4642⟩,⟨31817,-5763⟩⟩,⟨-114,279⟩,⟨⟨1,1⟩,⟨0,-1⟩,⟨0,0⟩⟩,⟨-157,84⟩⟩,⟨⟨⟨16056,11095⟩,⟨681,635⟩,⟨2742,-101⟩⟩,⟨309,-66⟩,⟨⟨-1,1⟩,⟨-1,0⟩,⟨0,0⟩⟩,⟨-129,-88⟩⟩,⟨⟨⟨6193,4932⟩,⟨-146,580⟩,⟨-668,1193⟩⟩,⟨-282,87⟩,⟨⟨1,1⟩,⟨1,1⟩,⟨0,0⟩⟩,⟨24,-101⟩⟩,⟨⟨⟨5205,19042⟩,⟨846,815⟩,⟨2481,3970⟩⟩,⟨129,-30⟩,⟨⟨-1,1⟩,⟨-1,0⟩,⟨0,0⟩⟩,⟨18,2⟩⟩,⟨⟨⟨-66288,9277⟩,⟨-3087,2786⟩,⟨-16161,7243⟩⟩,⟨66,-75⟩,⟨⟨-1,1⟩,⟨-1,0⟩,⟨0,0⟩⟩,⟨27,-49⟩⟩,⟨⟨⟨-2744,-11723⟩,⟨-240,-797⟩,⟨-113,-1900⟩⟩,⟨84,105⟩,⟨⟨0,-1⟩,⟨1,1⟩,⟨0,0⟩⟩,⟨15,26⟩⟩,⟨⟨⟨3427,15552⟩,⟨724,-846⟩,⟨-2466,-1184⟩⟩,⟨15,12⟩,⟨⟨1,1⟩,⟨-1,0⟩,⟨0,0⟩⟩,⟨3,2⟩⟩,⟨⟨⟨36366,-109355⟩,⟨6633,1688⟩,⟨-23490,12133⟩⟩,⟨156,249⟩,⟨⟨-1,1⟩,⟨-1,0⟩,⟨0,0⟩⟩,⟨33,-91⟩⟩,⟨⟨⟨95583,-19354⟩,⟨-1776,-1756⟩,⟨17968,918⟩⟩,⟨1059,114⟩,⟨⟨1,-1⟩,⟨0,1⟩,⟨0,0⟩⟩,⟨-234,-317⟩⟩,⟨⟨⟨-639,-20038⟩,⟨238,1609⟩,⟨2614,-2342⟩⟩,⟨-105,318⟩,⟨⟨1,-1⟩,⟨-1,1⟩,⟨0,0⟩⟩,⟨-123,49⟩⟩,⟨⟨⟨8339,-3690⟩,⟨-573,-244⟩,⟨-249,1752⟩⟩,⟨63,60⟩,⟨⟨-1,-1⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨-20,12⟩⟩,⟨⟨⟨17594,21105⟩,⟨-1512,1220⟩,⟨1650,-7080⟩⟩,⟨-126,51⟩,⟨⟨-1,-1⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨19,6⟩⟩,⟨⟨⟨17999,17278⟩,⟨447,317⟩,⟨-6827,-4693⟩⟩,⟨-159,-96⟩,⟨⟨1,0⟩,⟨1,1⟩,⟨0,0⟩⟩,⟨-15,88⟩⟩,⟨⟨⟨-18660,137901⟩,⟨-6995,6179⟩,⟨30960,-48779⟩⟩,⟨-795,636⟩,⟨⟨0,0⟩,⟨-1,0⟩,⟨0,0⟩⟩,⟨-498,313⟩⟩,⟨⟨⟨-4281,1572⟩,⟨-150,-211⟩,⟨1331,332⟩⟩,⟨45,-78⟩,⟨⟨0,0⟩,⟨1,-1⟩,⟨0,0⟩⟩,⟨55,-6⟩⟩,⟨⟨⟨75901,-4518⟩,⟨-992,3671⟩,⟨-9853,-7272⟩⟩,⟨147,-360⟩,⟨⟨1,1⟩,⟨0,-1⟩,⟨0,0⟩⟩,⟨173,-90⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre1 : ∀ i, prepared (obj ⟨1,0⟩ ⟨47,47⟩ ⟨2,1⟩ ⟨-917380028,-917380028⟩) ⟨47,47⟩ ⟨-917380028,-917380028⟩ (picked vs1 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject1 : ∀ i j, Arrives (picked vs1 i).w (picked vs1 j) → i=j := by
  apply injectTags _ (⟨10,22,74⟩ : Place 101) (⟨162,82,25⟩ : Place 181) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc1 : ∀ i : Fin 25, (test left ⟨47,47⟩ ⟨-917380028,-917380028⟩ (picked vs1 i).w && test right ⟨47,47⟩ ⟨-917380028,-917380028⟩ (picked vs1 i).w) = true → i.val ∈ [13, 14, 20, 24] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut0 : Reject ⟨47,47⟩ ⟨-917380028,-917380028⟩ (3*(picked vs0 ⟨0,by decide⟩).t) (picked vs0 ⟨0,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨-917380028,917380028⟩ ⟨-917380028,917380028⟩ ⟨1,0⟩ _ ⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩ 5757
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨47,0⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨47,0⟩:G)^5) (by decide) (by decide) (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=47) (n:=7) (j:=4762257332352) (m:=(⟨47,0⟩:G)^5) (by decide) (by decide) (by decide) ⟨47,0⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-28668126,-28668126⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (scalarRule _ _ (by decide))
  case hb => exact cpCert ⟨1,0⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut15 : Reject ⟨47,47⟩ ⟨-917380028,-917380028⟩ (3*(picked vs0 ⟨15,by decide⟩).t) (picked vs0 ⟨15,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨-917380028,917380028⟩ ⟨-917380028,917380028⟩ ⟨1,0⟩ _ ⟨⟨644846857,0⟩,⟨0,754985926⟩,⟨-158993315,-158993315⟩⟩ 31939
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨47,0⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨47,0⟩:G)^5) (by decide) (by decide) (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=47) (n:=7) (j:=4762257332352) (m:=(⟨47,0⟩:G)^5) (by decide) (by decide) (by decide) ⟨47,0⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-28668126,-28668126⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨0,-402⟩,⟨-23,0⟩,⟨238,238⟩⟩ ⟨⟨148,148⟩,⟨-671,671⟩,⟨674,0⟩⟩ ⟨⟨-757,-757⟩,⟨-1086,1086⟩,⟨-1159,0⟩⟩ ⟨-192,192⟩ ⟨0,565⟩ ⟨0,1225⟩ (by decide +kernel))
  case hb => exact cpCert ⟨416080785,0⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut38 : Reject ⟨47,47⟩ ⟨-917380028,-917380028⟩ (3*(picked vs1 ⟨13,by decide⟩).t) (picked vs1 ⟨13,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨-917380028,917380028⟩ ⟨-917380028,917380028⟩ ⟨1,0⟩ _ ⟨⟨534867400,176445473⟩,⟨-244016109,110460396⟩,⟨593355572,-289652266⟩⟩ 377825
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨47,0⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨47,0⟩:G)^5) (by decide) (by decide) (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=47) (n:=7) (j:=4762257332352) (m:=(⟨47,0⟩:G)^5) (by decide) (by decide) (by decide) ⟨47,0⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-28668126,-28668126⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨-545,-213⟩,⟨-771,-599⟩,⟨-335,80⟩⟩ ⟨⟨-400,-637⟩,⟨63,1156⟩,⟨222,-117⟩⟩ ⟨⟨357,-302⟩,⟨-596,615⟩,⟨-553,-377⟩⟩ ⟨93,98⟩ ⟨-367,527⟩ ⟨-143,269⟩ (by decide +kernel))
  case hb => exact cpCert ⟨-47663083,181681924⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut39 : Reject ⟨47,47⟩ ⟨-917380028,-917380028⟩ (3*(picked vs1 ⟨14,by decide⟩).t) (picked vs1 ⟨14,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨-917380028,917380028⟩ ⟨-917380028,917380028⟩ ⟨1,0⟩ _ ⟨⟨276552677,-31939318⟩,⟨264976837,-160164025⟩,⟨-480595339,302017706⟩⟩ 270786
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨47,0⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨47,0⟩:G)^5) (by decide) (by decide) (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=47) (n:=7) (j:=4762257332352) (m:=(⟨47,0⟩:G)^5) (by decide) (by decide) (by decide) ⟨47,0⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-28668126,-28668126⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨-79,453⟩,⟨177,79⟩,⟨-773,-283⟩⟩ ⟨⟨754,31⟩,⟨-483,925⟩,⟨504,1⟩⟩ ⟨⟨-412,925⟩,⟨593,-424⟩,⟨173,90⟩⟩ ⟨-265,-290⟩ ⟨257,-243⟩ ⟨96,19⟩ (by decide +kernel))
  case hb => exact cpCert ⟨-237184055,119266104⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut45 : Reject ⟨47,47⟩ ⟨-917380028,-917380028⟩ (3*(picked vs1 ⟨20,by decide⟩).t) (picked vs1 ⟨20,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨-917380028,917380028⟩ ⟨-917380028,917380028⟩ ⟨1,0⟩ _ ⟨⟨72317910,318094167⟩,⟨-103707696,-329987480⟩,⟨248582162,282288384⟩⟩ 311330
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨47,0⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨47,0⟩:G)^5) (by decide) (by decide) (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=47) (n:=7) (j:=4762257332352) (m:=(⟨47,0⟩:G)^5) (by decide) (by decide) (by decide) ⟨47,0⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-28668126,-28668126⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨2,282⟩,⟨161,878⟩,⟨289,27⟩⟩ ⟨⟨76,-224⟩,⟨-489,311⟩,⟨-1086,-60⟩⟩ ⟨⟨-862,-812⟩,⟨283,-442⟩,⟨438,-181⟩⟩ ⟨-154,-116⟩ ⟨-88,113⟩ ⟨-263,66⟩ (by decide +kernel))
  case hb => exact cpCert ⟨-393445947,-67652356⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut49 : Reject ⟨47,47⟩ ⟨-917380028,-917380028⟩ (3*(picked vs1 ⟨24,by decide⟩).t) (picked vs1 ⟨24,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨-917380028,917380028⟩ ⟨-917380028,917380028⟩ ⟨1,0⟩ _ ⟨⟨-279966426,-437941823⟩,⟨-308900448,461855568⟩,⟨490548111,-27174624⟩⟩ 515282
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨47,0⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨47,0⟩:G)^5) (by decide) (by decide) (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=47) (n:=7) (j:=4762257332352) (m:=(⟨47,0⟩:G)^5) (by decide) (by decide) (by decide) ⟨47,0⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-28668126,-28668126⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨-119,304⟩,⟨-47,416⟩,⟨422,625⟩⟩ ⟨⟨572,445⟩,⟨-94,907⟩,⟨-497,198⟩⟩ ⟨⟨268,-987⟩,⟨-419,733⟩,⟨-257,-90⟩⟩ ⟨-55,-177⟩ ⟨3,644⟩ ⟨298,623⟩ (by decide +kernel))
  case hb => exact cpCert ⟨-514239779,-230653740⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny0 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨1,0⟩:G) ⟨47,47⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (1 : Cb (⟨1,0⟩:G) ⟨47,47⟩) ⟨47,47⟩ ⟨-917380028,-917380028⟩ := by
  apply noExit φ S _ _ _ vs0 [0, 15] inject0 pre0 loc0
  intro i hi
  simp at hi
  rcases hi with hi|hi
  · obtain rfl : i = ⟨0,by decide⟩ := Fin.ext hi
    exact cut0
  · obtain rfl : i = ⟨15,by decide⟩ := Fin.ext hi
    exact cut15
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny1 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨1,0⟩:G) ⟨47,47⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (obj ⟨1,0⟩ ⟨47,47⟩ ⟨2,1⟩ ⟨-917380028,-917380028⟩) ⟨47,47⟩ ⟨-917380028,-917380028⟩ := by
  apply noExit φ S _ _ _ vs1 [13, 14, 20, 24] inject1 pre1 loc1
  intro i hi
  simp at hi
  rcases hi with hi|hi|hi|hi
  · obtain rfl : i = ⟨13,by decide⟩ := Fin.ext hi
    exact cut38
  · obtain rfl : i = ⟨14,by decide⟩ := Fin.ext hi
    exact cut39
  · obtain rfl : i = ⟨20,by decide⟩ := Fin.ext hi
    exact cut45
  · obtain rfl : i = ⟨24,by decide⟩ := Fin.ext hi
    exact cut49
end F105
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma done105 (clh : Squarefree ((⟨1,0⟩:G)*⟨47,47⟩) → Short ⟨1,0⟩ ⟨47,47⟩) : ¬ bad ⟨47,47⟩ := by
  have he : Squarefree (⟨1,0⟩:G) := (by exact IsUnit.squarefree (Zsqrtd.norm_eq_one_iff.mp (by decide)))
  have hf : Squarefree (⟨47,47⟩:G) := (sfTwo ⟨1,-1⟩ ⟨0,47⟩ (by decide) (cp (by decide)) (by decide) (inertSF 47 ⟨0,1⟩ (by decide) (by decide) (by decide) (by decide)))
  have hp : IsCoprime (⟨1,0⟩:G) ⟨47,47⟩ := (cp (by decide))
  have hh := clh (squarefree_mul_iff.mpr ⟨hp.isRelPrime,he,hf⟩)
  obtain ⟨K,_,_,φ,S⟩ := construct (by decide) he hf hp
    (lower hh (mul_ne_zero he.ne_zero hf.ne_zero))
  apply splitCase (e:=⟨1,0⟩) (f:=⟨47,47⟩) _ ⟨1,0⟩ ⟨2,1⟩ (by decide) (by decide)
    (by unfold multiple;decide)
  · exact F105.deny0 φ S
  · right; right; exact F105.deny1 φ S
namespace F106
def vs0 : List (Rep ⟨2,1⟩ ⟨13,-3⟩) := [⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨54,611⟩,⟨22,117⟩,⟨-17,113⟩⟩,⟨-14,-51⟩,⟨⟨54,611⟩,⟨22,117⟩,⟨-17,113⟩⟩,⟨-3,-13⟩⟩,⟨⟨⟨-1692,2321⟩,⟨-399,359⟩,⟨-294,965⟩⟩,⟨1,60⟩,⟨⟨-1692,2321⟩,⟨-399,359⟩,⟨-294,965⟩⟩,⟨-12,-2⟩⟩,⟨⟨⟨-385,-336⟩,⟨-13,69⟩,⟨96,-72⟩⟩,⟨3,20⟩,⟨⟨-385,-336⟩,⟨-13,69⟩,⟨96,-72⟩⟩,⟨7,1⟩⟩,⟨⟨⟨6520,6853⟩,⟨-1249,306⟩,⟨124,-2329⟩⟩,⟨-4,1⟩,⟨⟨6520,6853⟩,⟨-1249,306⟩,⟨124,-2329⟩⟩,⟨1,2⟩⟩,⟨⟨⟨-239,-286⟩,⟨82,157⟩,⟨-180,336⟩⟩,⟨-47,-12⟩,⟨⟨-239,-286⟩,⟨82,157⟩,⟨-180,336⟩⟩,⟨-4,-5⟩⟩,⟨⟨⟨-28,-53⟩,⟨0,10⟩,⟨23,-3⟩⟩,⟨12,5⟩,⟨⟨-28,-53⟩,⟨0,10⟩,⟨23,-3⟩⟩,⟨4,0⟩⟩,⟨⟨⟨1023,-358⟩,⟨-142,-124⟩,⟨22,308⟩⟩,⟨23,42⟩,⟨⟨1023,-358⟩,⟨-142,-124⟩,⟨22,308⟩⟩,⟨-25,1⟩⟩,⟨⟨⟨-163,-390⟩,⟨1,-25⟩,⟨47,-93⟩⟩,⟨3,-40⟩,⟨⟨-163,-390⟩,⟨1,-25⟩,⟨47,-93⟩⟩,⟨-9,2⟩⟩,⟨⟨⟨51,-746⟩,⟨106,20⟩,⟨-167,187⟩⟩,⟨23,18⟩,⟨⟨51,-746⟩,⟨106,20⟩,⟨-167,187⟩⟩,⟨-5,9⟩⟩,⟨⟨⟨-2392,-1369⟩,⟨282,200⟩,⟨-187,-914⟩⟩,⟨-113,-92⟩,⟨⟨-2392,-1369⟩,⟨282,200⟩,⟨-187,-914⟩⟩,⟨-31,34⟩⟩,⟨⟨⟨6807,-4832⟩,⟨-1071,-436⟩,⟨699,2030⟩⟩,⟨-1,44⟩,⟨⟨6807,-4832⟩,⟨-1071,-436⟩,⟨699,2030⟩⟩,⟨-1,-3⟩⟩,⟨⟨⟨-184,-905⟩,⟨76,-147⟩,⟨62,-102⟩⟩,⟨20,7⟩,⟨⟨-184,-905⟩,⟨76,-147⟩,⟨62,-102⟩⟩,⟨7,-6⟩⟩,⟨⟨⟨-1017,436⟩,⟨-135,58⟩,⟨-213,165⟩⟩,⟨-11,-6⟩,⟨⟨-1017,436⟩,⟨-135,58⟩,⟨-213,165⟩⟩,⟨-4,3⟩⟩,⟨⟨⟨3477,-3146⟩,⟨-741,106⟩,⟨674,443⟩⟩,⟨45,98⟩,⟨⟨3477,-3146⟩,⟨-741,106⟩,⟨674,443⟩⟩,⟨12,-46⟩⟩,⟨⟨⟨98,11⟩,⟨-7,-10⟩,⟨8,14⟩⟩,⟨-10,-13⟩,⟨⟨98,11⟩,⟨-7,-10⟩,⟨8,14⟩⟩,⟨3,-4⟩⟩,⟨⟨⟨126,-229⟩,⟨5,-19⟩,⟨-8,-52⟩⟩,⟨-22,-3⟩,⟨⟨126,-229⟩,⟨5,-19⟩,⟨-8,-52⟩⟩,⟨2,-13⟩⟩,⟨⟨⟨-176,-189⟩,⟨-29,-13⟩,⟨-31,-20⟩⟩,⟨-9,14⟩,⟨⟨-176,-189⟩,⟨-29,-13⟩,⟨-31,-20⟩⟩,⟨0,-8⟩⟩,⟨⟨⟨-444,1⟩,⟨-56,2⟩,⟨-101,19⟩⟩,⟨-4,-9⟩,⟨⟨-444,1⟩,⟨-56,2⟩,⟨-101,19⟩⟩,⟨3,-4⟩⟩,⟨⟨⟨-3921,-912⟩,⟨440,-431⟩,⟨399,947⟩⟩,⟨-41,36⟩,⟨⟨-3921,-912⟩,⟨440,-431⟩,⟨399,947⟩⟩,⟨2,6⟩⟩,⟨⟨⟨-316,-295⟩,⟨-2,21⟩,⟨45,-26⟩⟩,⟨16,31⟩,⟨⟨-316,-295⟩,⟨-2,21⟩,⟨45,-26⟩⟩,⟨0,17⟩⟩,⟨⟨⟨-878,-763⟩,⟨-29,156⟩,⟨242,-176⟩⟩,⟨-10,29⟩,⟨⟨-878,-763⟩,⟨-29,156⟩,⟨242,-176⟩⟩,⟨4,-8⟩⟩,⟨⟨⟨719,710⟩,⟨173,40⟩,⟨-317,-135⟩⟩,⟨5,88⟩,⟨⟨719,710⟩,⟨173,40⟩,⟨-317,-135⟩⟩,⟨40,14⟩⟩,⟨⟨⟨-280,-13⟩,⟨21,-35⟩,⟨42,51⟩⟩,⟨-15,2⟩,⟨⟨-280,-13⟩,⟨21,-35⟩,⟨42,51⟩⟩,⟨-6,-10⟩⟩,⟨⟨⟨-181,-826⟩,⟨161,-52⟩,⟨76,207⟩⟩,⟨-19,-60⟩,⟨⟨-181,-826⟩,⟨161,-52⟩,⟨76,207⟩⟩,⟨-8,-25⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre0 : ∀ i, prepared (1 : Cb (⟨2,1⟩:G) ⟨13,-3⟩) ⟨51,43⟩ ⟨-2005344556,-2168798308⟩ (picked vs0 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject0 : ∀ i j, Arrives (picked vs0 i).w (picked vs0 j) → i=j := by
  apply injectTags _ (⟨9,13,26⟩ : Place 41) (⟨32,17,39⟩ : Place 41) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc0 : ∀ i : Fin 25, (test left ⟨51,43⟩ ⟨-2005344556,-2168798308⟩ (picked vs0 i).w && test right ⟨51,43⟩ ⟨-2005344556,-2168798308⟩ (picked vs0 i).w) = true → i.val ∈ [0] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut0 : Reject ⟨51,43⟩ ⟨-2005344556,-2168798308⟩ (3*(picked vs0 ⟨0,by decide⟩).t) (picked vs0 ⟨0,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨-2005344556,-2168798308⟩ ⟨-1235897484,-466450412⟩ ⟨1,0⟩ _ ⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩ 5757
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨2,1⟩:G)^11*(⟨8,5⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨2,1⟩:G)^10*(⟨8,5⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (lost5 (p:=⟨2,1⟩) (q:=⟨2,-1⟩) (fromPrime (by decide)) (by decide) (cpCert ⟨-1,0⟩ (by decide)) (special5 _ _) 10) (cpCert ⟨-360,419⟩ (by decide))) (loses (oddOk (p:=89) (n:=7) (j:=787317761140416) (m:=(⟨8,5⟩:G)^5) (by decide) (by decide) (by decide) ⟨8,5⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-48595,-14161⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (scalarRule _ _ (by decide))
  case hb => exact cpCert ⟨1,0⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny0 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨2,1⟩:G) ⟨13,-3⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (1 : Cb (⟨2,1⟩:G) ⟨13,-3⟩) ⟨51,43⟩ ⟨-2005344556,-2168798308⟩ := by
  apply noExit φ S _ _ _ vs0 [0] inject0 pre0 loc0
  intro i hi
  simp at hi
  · obtain rfl : i = ⟨0,by decide⟩ := Fin.ext hi
    exact cut0
end F106
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma done106 (clh : Squarefree ((⟨2,1⟩:G)*⟨13,-3⟩) → Short ⟨2,1⟩ ⟨13,-3⟩) : ¬ bad ⟨51,43⟩ := by
  have he : Squarefree (⟨2,1⟩:G) := (sfPrime (by decide))
  have hf : Squarefree (⟨13,-3⟩:G) := (sfTwo ⟨1,-1⟩ ⟨8,5⟩ (by decide) (cp (by decide)) (by decide) (sfPrime (by decide)))
  have hp : IsCoprime (⟨2,1⟩:G) ⟨13,-3⟩ := (cp (by decide))
  have hh := clh (squarefree_mul_iff.mpr ⟨hp.isRelPrime,he,hf⟩)
  obtain ⟨K,_,_,φ,S⟩ := construct (by decide) he hf hp
    (lower hh (mul_ne_zero he.ne_zero hf.ne_zero))
  apply splitCase (e:=⟨2,1⟩) (f:=⟨13,-3⟩) _ ⟨2,1⟩ ⟨0,2⟩ (by decide) (by decide)
    (by unfold multiple;decide)
  · exact F106.deny0 φ S
  · right;left;unfold multiple;decide
namespace F107
def vs0 : List (Rep ⟨2,-1⟩ ⟨3,13⟩) := [⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-745,-528⟩,⟨80,126⟩,⟨219,-81⟩⟩,⟨11,4⟩,⟨⟨-745,-528⟩,⟨80,126⟩,⟨219,-81⟩⟩,⟨-3,2⟩⟩,⟨⟨⟨-2091,2510⟩,⟨-285,-2373⟩,⟨-1637,3180⟩⟩,⟨-160,77⟩,⟨⟨-2091,2510⟩,⟨-285,-2373⟩,⟨-1637,3180⟩⟩,⟨87,31⟩⟩,⟨⟨⟨512,2067⟩,⟨269,185⟩,⟨147,535⟩⟩,⟨6,-25⟩,⟨⟨512,2067⟩,⟨269,185⟩,⟨147,535⟩⟩,⟨-6,3⟩⟩,⟨⟨⟨-1407,490⟩,⟨-82,-196⟩,⟨398,243⟩⟩,⟨30,-49⟩,⟨⟨-1407,490⟩,⟨-82,-196⟩,⟨398,243⟩⟩,⟨-20,-12⟩⟩,⟨⟨⟨-361,32⟩,⟨-2,49⟩,⟨-67,30⟩⟩,⟨33,-8⟩,⟨⟨-361,32⟩,⟨-2,49⟩,⟨-67,30⟩⟩,⟨4,-4⟩⟩,⟨⟨⟨-329,-310⟩,⟨28,56⟩,⟨106,-49⟩⟩,⟨10,-7⟩,⟨⟨-329,-310⟩,⟨28,56⟩,⟨106,-49⟩⟩,⟨-2,3⟩⟩,⟨⟨⟨-400,-23⟩,⟨-35,56⟩,⟨-100,-28⟩⟩,⟨-34,19⟩,⟨⟨-400,-23⟩,⟨-35,56⟩,⟨-100,-28⟩⟩,⟨21,-11⟩⟩,⟨⟨⟨2381,-960⟩,⟨-348,27⟩,⟨-1,633⟩⟩,⟨1,0⟩,⟨⟨2381,-960⟩,⟨-348,27⟩,⟨-1,633⟩⟩,⟨0,0⟩⟩,⟨⟨⟨355,248⟩,⟨-100,-8⟩,⟨-169,172⟩⟩,⟨30,13⟩,⟨⟨355,248⟩,⟨-100,-8⟩,⟨-169,172⟩⟩,⟨7,11⟩⟩,⟨⟨⟨6042,-1699⟩,⟨470,-717⟩,⟨1461,-657⟩⟩,⟨44,45⟩,⟨⟨6042,-1699⟩,⟨470,-717⟩,⟨1461,-657⟩⟩,⟨17,-14⟩⟩,⟨⟨⟨-1270,-311⟩,⟨-192,29⟩,⟨-269,-87⟩⟩,⟨-40,-39⟩,⟨⟨-1270,-311⟩,⟨-192,29⟩,⟨-269,-87⟩⟩,⟨2,46⟩⟩,⟨⟨⟨-107,8⟩,⟨-28,-31⟩,⟨52,6⟩⟩,⟨3,28⟩,⟨⟨-107,8⟩,⟨-28,-31⟩,⟨52,6⟩⟩,⟨-12,-5⟩⟩,⟨⟨⟨1791,-932⟩,⟨121,-250⟩,⟨395,-241⟩⟩,⟨25,-26⟩,⟨⟨1791,-932⟩,⟨121,-250⟩,⟨395,-241⟩⟩,⟨2,-14⟩⟩,⟨⟨⟨637,2010⟩,⟨216,133⟩,⟨247,412⟩⟩,⟨-15,4⟩,⟨⟨637,2010⟩,⟨216,133⟩,⟨247,412⟩⟩,⟨-4,-2⟩⟩,⟨⟨⟨179,-960⟩,⟨128,3⟩,⟨-243,96⟩⟩,⟨-7,-32⟩,⟨⟨179,-960⟩,⟨128,3⟩,⟨-243,96⟩⟩,⟨-18,-4⟩⟩,⟨⟨⟨-5,-874⟩,⟨-214,-154⟩,⟨-78,-385⟩⟩,⟨82,13⟩,⟨⟨-5,-874⟩,⟨-214,-154⟩,⟨-78,-385⟩⟩,⟨15,19⟩⟩,⟨⟨⟨-186,241⟩,⟨-27,17⟩,⟨-106,49⟩⟩,⟨-1,-14⟩,⟨⟨-186,241⟩,⟨-27,17⟩,⟨-106,49⟩⟩,⟨6,2⟩⟩,⟨⟨⟨265,612⟩,⟨58,46⟩,⟨73,94⟩⟩,⟨8,13⟩,⟨⟨265,612⟩,⟨58,46⟩,⟨73,94⟩⟩,⟨1,-4⟩⟩,⟨⟨⟨3915,2056⟩,⟨-454,-470⟩,⟨-828,671⟩⟩,⟨-72,25⟩,⟨⟨3915,2056⟩,⟨-454,-470⟩,⟨-828,671⟩⟩,⟨11,-9⟩⟩,⟨⟨⟨-2797,842⟩,⟨-197,-346⟩,⟨597,414⟩⟩,⟨5,24⟩,⟨⟨-2797,842⟩,⟨-197,-346⟩,⟨597,414⟩⟩,⟨-5,1⟩⟩,⟨⟨⟨294,141⟩,⟨42,-13⟩,⟨76,24⟩⟩,⟨-6,1⟩,⟨⟨294,141⟩,⟨42,-13⟩,⟨76,24⟩⟩,⟨3,3⟩⟩,⟨⟨⟨-522,1475⟩,⟨-211,-26⟩,⟨366,-122⟩⟩,⟨0,1⟩,⟨⟨-522,1475⟩,⟨-211,-26⟩,⟨366,-122⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-201,226⟩,⟨6,-37⟩,⟨99,83⟩⟩,⟨-11,-4⟩,⟨⟨-201,226⟩,⟨6,-37⟩,⟨99,83⟩⟩,⟨-1,3⟩⟩,⟨⟨⟨360,-2837⟩,⟨-171,363⟩,⟨613,372⟩⟩,⟨29,-14⟩,⟨⟨360,-2837⟩,⟨-171,363⟩,⟨613,372⟩⟩,⟨18,7⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre0 : ∀ i, prepared (1 : Cb (⟨2,-1⟩:G) ⟨3,13⟩) ⟨61,27⟩ ⟨-144878356,2950271708⟩ (picked vs0 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject0 : ∀ i j, Arrives (picked vs0 i).w (picked vs0 j) → i=j := by
  apply injectTags _ (⟨11,1,28⟩ : Place 61) (⟨11,13,35⟩ : Place 61) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc0 : ∀ i : Fin 25, (test left ⟨61,27⟩ ⟨-144878356,2950271708⟩ (picked vs0 i).w && test right ⟨61,27⟩ ⟨-144878356,2950271708⟩ (picked vs0 i).w) = true → i.val ∈ [] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny0 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨2,-1⟩:G) ⟨3,13⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (1 : Cb (⟨2,-1⟩:G) ⟨3,13⟩) ⟨61,27⟩ ⟨-144878356,2950271708⟩ := by
  apply noExit φ S _ _ _ vs0 [] inject0 pre0 loc0
  intro i hi
  simp at hi
end F107
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma done107 (clh : Squarefree ((⟨2,-1⟩:G)*⟨3,13⟩) → Short ⟨2,-1⟩ ⟨3,13⟩) : ¬ bad ⟨61,27⟩ := by
  have he : Squarefree (⟨2,-1⟩:G) := (sfPrime (by decide))
  have hf : Squarefree (⟨3,13⟩:G) := (sfTwo ⟨1,-1⟩ ⟨-5,8⟩ (by decide) (cp (by decide)) (by decide) (sfPrime (by decide)))
  have hp : IsCoprime (⟨2,-1⟩:G) ⟨3,13⟩ := (cp (by decide))
  have hh := clh (squarefree_mul_iff.mpr ⟨hp.isRelPrime,he,hf⟩)
  obtain ⟨K,_,_,φ,S⟩ := construct (by decide) he hf hp
    (lower hh (mul_ne_zero he.ne_zero hf.ne_zero))
  apply splitCase (e:=⟨2,-1⟩) (f:=⟨3,13⟩) _ ⟨2,-1⟩ ⟨1,0⟩ (by decide) (by decide)
    (by unfold multiple;decide)
  · exact F107.deny0 φ S
  · right;left;unfold multiple;decide
namespace F108
def vs0 : List (Rep ⟨1,0⟩ ⟨65,15⟩) := [⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-1588,-595⟩,⟨-67,74⟩,⟨-36,-166⟩⟩,⟨-82,35⟩,⟨⟨-1588,-595⟩,⟨-67,74⟩,⟨-36,-166⟩⟩,⟨72,32⟩⟩,⟨⟨⟨3657,-3978⟩,⟨-378,-15⟩,⟨770,1136⟩⟩,⟨29,-104⟩,⟨⟨3657,-3978⟩,⟨-378,-15⟩,⟨770,1136⟩⟩,⟨30,11⟩⟩,⟨⟨⟨2018,517⟩,⟨-74,24⟩,⟨-194,-160⟩⟩,⟨46,11⟩,⟨⟨2018,517⟩,⟨-74,24⟩,⟨-194,-160⟩⟩,⟨21,32⟩⟩,⟨⟨⟨-1535,-426⟩,⟨66,-181⟩,⟨63,787⟩⟩,⟨35,16⟩,⟨⟨-1535,-426⟩,⟨66,-181⟩,⟨63,787⟩⟩,⟨-15,-22⟩⟩,⟨⟨⟨1935,-716⟩,⟨110,-64⟩,⟨452,-220⟩⟩,⟨15,-4⟩,⟨⟨1935,-716⟩,⟨110,-64⟩,⟨452,-220⟩⟩,⟨-4,-9⟩⟩,⟨⟨⟨3350,-2699⟩,⟨-196,19⟩,⟨86,717⟩⟩,⟨10,-91⟩,⟨⟨3350,-2699⟩,⟨-196,19⟩,⟨86,717⟩⟩,⟨47,17⟩⟩,⟨⟨⟨-1190,333⟩,⟨145,-193⟩,⟨-548,-1123⟩⟩,⟨25,-12⟩,⟨⟨-1190,333⟩,⟨145,-193⟩,⟨-548,-1123⟩⟩,⟨-9,-13⟩⟩,⟨⟨⟨-2850,-2743⟩,⟨-19,203⟩,⟨799,-423⟩⟩,⟨-40,37⟩,⟨⟨-2850,-2743⟩,⟨-19,203⟩,⟨799,-423⟩⟩,⟨-42,-2⟩⟩,⟨⟨⟨-1934,311⟩,⟨87,96⟩,⟨148,-527⟩⟩,⟨18,17⟩,⟨⟨-1934,311⟩,⟨87,96⟩,⟨148,-527⟩⟩,⟨-1,6⟩⟩,⟨⟨⟨232,-403⟩,⟨18,23⟩,⟨-108,8⟩⟩,⟨14,11⟩,⟨⟨232,-403⟩,⟨18,23⟩,⟨-108,8⟩⟩,⟨-7,-5⟩⟩,⟨⟨⟨2665,9796⟩,⟨680,-120⟩,⟨-471,-648⟩⟩,⟨-30,-61⟩,⟨⟨2665,9796⟩,⟨680,-120⟩,⟨-471,-648⟩⟩,⟨4,1⟩⟩,⟨⟨⟨-11233,33120⟩,⟨-403,-1839⟩,⟨3203,-789⟩⟩,⟨53,-150⟩,⟨⟨-11233,33120⟩,⟨-403,-1839⟩,⟨3203,-789⟩⟩,⟨-22,82⟩⟩,⟨⟨⟨-34,885⟩,⟨22,99⟩,⟨196,265⟩⟩,⟨16,35⟩,⟨⟨-34,885⟩,⟨22,99⟩,⟨196,265⟩⟩,⟨-7,-3⟩⟩,⟨⟨⟨11565,7346⟩,⟨-303,-497⟩,⟨-3132,1828⟩⟩,⟨-75,274⟩,⟨⟨11565,7346⟩,⟨-303,-497⟩,⟨-3132,1828⟩⟩,⟨-2,-109⟩⟩,⟨⟨⟨-572,-1535⟩,⟨-50,85⟩,⟨400,38⟩⟩,⟨-8,-15⟩,⟨⟨-572,-1535⟩,⟨-50,85⟩,⟨400,38⟩⟩,⟨5,-3⟩⟩,⟨⟨⟨972,425⟩,⟨-6,-2⟩,⟨-196,-29⟩⟩,⟨53,20⟩,⟨⟨972,425⟩,⟨-6,-2⟩,⟨-196,-29⟩⟩,⟨-4,10⟩⟩,⟨⟨⟨11877,-2982⟩,⟨-575,-36⟩,⟨823,3847⟩⟩,⟨39,4⟩,⟨⟨11877,-2982⟩,⟨-575,-36⟩,⟨823,3847⟩⟩,⟨9,15⟩⟩,⟨⟨⟨1286,245⟩,⟨-19,-19⟩,⟨51,207⟩⟩,⟨-64,25⟩,⟨⟨1286,245⟩,⟨-19,-19⟩,⟨51,207⟩⟩,⟨47,6⟩⟩,⟨⟨⟨-42,437⟩,⟨26,-12⟩,⟨-104,-77⟩⟩,⟨-19,-14⟩,⟨⟨-42,437⟩,⟨26,-12⟩,⟨-104,-77⟩⟩,⟨-9,10⟩⟩,⟨⟨⟨3,22⟩,⟨1,-1⟩,⟨-6,-1⟩⟩,⟨-4,1⟩,⟨⟨3,22⟩,⟨1,-1⟩,⟨-6,-1⟩⟩,⟨2,0⟩⟩,⟨⟨⟨-2488,1163⟩,⟨-114,146⟩,⟨-691,446⟩⟩,⟨-81,-26⟩,⟨⟨-2488,1163⟩,⟨-114,146⟩,⟨-691,446⟩⟩,⟨-47,-7⟩⟩,⟨⟨⟨22841,-7280⟩,⟨1223,-576⟩,⟨5519,-1783⟩⟩,⟨-59,80⟩,⟨⟨22841,-7280⟩,⟨1223,-576⟩,⟨5519,-1783⟩⟩,⟨-33,41⟩⟩,⟨⟨⟨-963,-698⟩,⟨-69,73⟩,⟨-271,130⟩⟩,⟨-76,-59⟩,⟨⟨-963,-698⟩,⟨-69,73⟩,⟨-271,130⟩⟩,⟨-16,-22⟩⟩,⟨⟨⟨3239,-1770⟩,⟨246,-140⟩,⟨897,-256⟩⟩,⟨-26,-25⟩,⟨⟨3239,-1770⟩,⟨246,-140⟩,⟨897,-256⟩⟩,⟨8,-18⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre0 : ∀ i, prepared (1 : Cb (⟨1,0⟩:G) ⟨65,15⟩) ⟨65,15⟩ ⟨558837500,1196962500⟩ (picked vs0 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject0 : ∀ i j, Arrives (picked vs0 i).w (picked vs0 j) → i=j := by
  apply injectTags _ (⟨9,31,21⟩ : Place 41) (⟨10,71,77⟩ : Place 101) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc0 : ∀ i : Fin 25, (test left ⟨65,15⟩ ⟨558837500,1196962500⟩ (picked vs0 i).w && test right ⟨65,15⟩ ⟨558837500,1196962500⟩ (picked vs0 i).w) = true → i.val ∈ [0] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut0 : Reject ⟨65,15⟩ ⟨558837500,1196962500⟩ (3*(picked vs0 ⟨0,by decide⟩).t) (picked vs0 ⟨0,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨1196962500,-558837500⟩ ⟨239392500,-111767500⟩ ⟨1,0⟩ _ ⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩ 5757
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨2,-1⟩:G)^5*(⟨2,1⟩:G)^5*(⟨8,-5⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨2,-1⟩:G)^4*(⟨2,1⟩:G)^4*(⟨8,-5⟩:G)^5) (by decide) (by decide) (losses (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (lost5 (p:=⟨2,-1⟩) (q:=⟨2,1⟩) (fromPrime (by decide)) (by decide) (cpCert ⟨-1,0⟩ (by decide)) (otherFive _ _) 4) (cpCert ⟨2,-4⟩ (by decide))) (lost5 (p:=⟨2,1⟩) (q:=⟨2,-1⟩) (fromPrime (by decide)) (by decide) (cpCert ⟨-1,0⟩ (by decide)) (special5 _ _) 4) (cpCert ⟨-8,-10⟩ (by decide))) (loses (oddOk (p:=89) (n:=7) (j:=787317761140416) (m:=(⟨8,-5⟩:G)^5) (by decide) (by decide) (by decide) ⟨8,-5⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨35058,38868⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (scalarRule _ _ (by decide))
  case hb => exact cpCert ⟨1,0⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny0 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨1,0⟩:G) ⟨65,15⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (1 : Cb (⟨1,0⟩:G) ⟨65,15⟩) ⟨65,15⟩ ⟨558837500,1196962500⟩ := by
  apply noExit φ S _ _ _ vs0 [0] inject0 pre0 loc0
  intro i hi
  simp at hi
  · obtain rfl : i = ⟨0,by decide⟩ := Fin.ext hi
    exact cut0
end F108
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma done108 (clh : Squarefree ((⟨1,0⟩:G)*⟨65,15⟩) → Short ⟨1,0⟩ ⟨65,15⟩) : ¬ bad ⟨65,15⟩ := by
  have he : Squarefree (⟨1,0⟩:G) := (by exact IsUnit.squarefree (Zsqrtd.norm_eq_one_iff.mp (by decide)))
  have hf : Squarefree (⟨65,15⟩:G) := (sfTwo ⟨1,-1⟩ ⟨25,40⟩ (by decide) (cp (by decide)) (by decide) (sfTwo ⟨2,-1⟩ ⟨2,21⟩ (by decide) (cpCert ⟨-3,9⟩ (by decide)) (by decide) (sfTwo ⟨2,1⟩ ⟨5,8⟩ (by decide) (cp (by decide)) (by decide) (sfPrime (by decide)))))
  have hp : IsCoprime (⟨1,0⟩:G) ⟨65,15⟩ := (cp (by decide))
  have hh := clh (squarefree_mul_iff.mpr ⟨hp.isRelPrime,he,hf⟩)
  obtain ⟨K,_,_,φ,S⟩ := construct (by decide) he hf hp
    (lower hh (mul_ne_zero he.ne_zero hf.ne_zero))
  apply splitCase (e:=⟨1,0⟩) (f:=⟨65,15⟩) _ ⟨1,0⟩ ⟨2,0⟩ (by decide) (by decide)
    (by unfold multiple;decide)
  · exact F108.deny0 φ S
  · right;left;unfold multiple;decide
namespace F109
def vs0 : List (Rep ⟨1,0⟩ ⟨53,41⟩) := [⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨1078,-25⟩,⟨43,-53⟩,⟨279,-61⟩⟩,⟨44,-41⟩,⟨⟨1078,-25⟩,⟨43,-53⟩,⟨279,-61⟩⟩,⟨-23,14⟩⟩,⟨⟨⟨621,-6⟩,⟨77,7⟩,⟨337,-100⟩⟩,⟨16,19⟩,⟨⟨621,-6⟩,⟨77,7⟩,⟨337,-100⟩⟩,⟨-6,-1⟩⟩,⟨⟨⟨-214,-2475⟩,⟨161,-8⟩,⟨-352,487⟩⟩,⟨40,-27⟩,⟨⟨-214,-2475⟩,⟨161,-8⟩,⟨-352,487⟩⟩,⟨3,-17⟩⟩,⟨⟨⟨279,252⟩,⟨5,23⟩,⟨8,70⟩⟩,⟨19,-36⟩,⟨⟨279,252⟩,⟨5,23⟩,⟨8,70⟩⟩,⟨-1,-14⟩⟩,⟨⟨⟨13964,-2979⟩,⟨89,813⟩,⟨-2640,-1799⟩⟩,⟨137,-8⟩,⟨⟨13964,-2979⟩,⟨89,813⟩,⟨-2640,-1799⟩⟩,⟨-61,-22⟩⟩,⟨⟨⟨1141,-512⟩,⟨34,-60⟩,⟨197,-145⟩⟩,⟨-15,4⟩,⟨⟨1141,-512⟩,⟨34,-60⟩,⟨197,-145⟩⟩,⟨1,-8⟩⟩,⟨⟨⟨50,-143⟩,⟨9,73⟩,⟨277,159⟩⟩,⟨0,-23⟩,⟨⟨50,-143⟩,⟨9,73⟩,⟨277,159⟩⟩,⟨10,-15⟩⟩,⟨⟨⟨-876,-1511⟩,⟨133,-30⟩,⟨-182,535⟩⟩,⟨38,-55⟩,⟨⟨-876,-1511⟩,⟨133,-30⟩,⟨-182,535⟩⟩,⟨-2,-6⟩⟩,⟨⟨⟨117,-3252⟩,⟨-42,-103⟩,⟨746,-911⟩⟩,⟨-151,-56⟩,⟨⟨117,-3252⟩,⟨-42,-103⟩,⟨746,-911⟩⟩,⟨26,-1⟩⟩,⟨⟨⟨933,-1772⟩,⟨-148,77⟩,⟨530,298⟩⟩,⟨-37,28⟩,⟨⟨933,-1772⟩,⟨-148,77⟩,⟨530,298⟩⟩,⟨3,19⟩⟩,⟨⟨⟨-108,3297⟩,⟨-172,-7⟩,⟨590,-451⟩⟩,⟨24,61⟩,⟨⟨-108,3297⟩,⟨-172,-7⟩,⟨590,-451⟩⟩,⟨-21,-14⟩⟩,⟨⟨⟨448,-141⟩,⟨-12,16⟩,⟨-38,5⟩⟩,⟨15,-2⟩,⟨⟨448,-141⟩,⟨-12,16⟩,⟨-38,5⟩⟩,⟨-1,-5⟩⟩,⟨⟨⟨-848,-4029⟩,⟨-130,-256⟩,⟨-175,-913⟩⟩,⟨-16,5⟩,⟨⟨-848,-4029⟩,⟨-130,-256⟩,⟨-175,-913⟩⟩,⟨-4,1⟩⟩,⟨⟨⟨978,295⟩,⟨13,116⟩,⟨-469,-63⟩⟩,⟨70,61⟩,⟨⟨978,295⟩,⟨13,116⟩,⟨-469,-63⟩⟩,⟨-1,75⟩⟩,⟨⟨⟨36966,5119⟩,⟨107,1698⟩,⟨-8078,-6074⟩⟩,⟨106,39⟩,⟨⟨36966,5119⟩,⟨107,1698⟩,⟨-8078,-6074⟩⟩,⟨10,30⟩⟩,⟨⟨⟨-365,288⟩,⟨-14,27⟩,⟨-95,85⟩⟩,⟨19,16⟩,⟨⟨-365,288⟩,⟨-14,27⟩,⟨-95,85⟩⟩,⟨4,-11⟩⟩,⟨⟨⟨-234,-1009⟩,⟨50,-4⟩,⟨-178,170⟩⟩,⟨-18,5⟩,⟨⟨-234,-1009⟩,⟨50,-4⟩,⟨-178,170⟩⟩,⟨-10,-2⟩⟩,⟨⟨⟨-1589,-3226⟩,⟨135,93⟩,⟨102,200⟩⟩,⟨23,-42⟩,⟨⟨-1589,-3226⟩,⟨135,93⟩,⟨102,200⟩⟩,⟨-16,13⟩⟩,⟨⟨⟨-2883,-204⟩,⟨137,124⟩,⟨271,-719⟩⟩,⟨-9,-26⟩,⟨⟨-2883,-204⟩,⟨137,124⟩,⟨271,-719⟩⟩,⟨11,0⟩⟩,⟨⟨⟨-4164,1881⟩,⟨-175,201⟩,⟨-857,683⟩⟩,⟨-18,5⟩,⟨⟨-4164,1881⟩,⟨-175,201⟩,⟨-857,683⟩⟩,⟨-13,-2⟩⟩,⟨⟨⟨95,-96⟩,⟨-3,-11⟩,⟨22,-53⟩⟩,⟨2,15⟩,⟨⟨95,-96⟩,⟨-3,-11⟩,⟨22,-53⟩⟩,⟨-3,7⟩⟩,⟨⟨⟨-334,-89⟩,⟨-16,1⟩,⟨-80,-26⟩⟩,⟨2,15⟩,⟨⟨-334,-89⟩,⟨-16,1⟩,⟨-80,-26⟩⟩,⟨8,-12⟩⟩,⟨⟨⟨137,-434⟩,⟨-3,9⟩,⟨-11,-157⟩⟩,⟨-25,-48⟩,⟨⟨137,-434⟩,⟨-3,9⟩,⟨-11,-157⟩⟩,⟨-23,39⟩⟩,⟨⟨⟨321,-306⟩,⟨-24,0⟩,⟨43,79⟩⟩,⟨1,-6⟩,⟨⟨321,-306⟩,⟨-24,0⟩,⟨43,79⟩⟩,⟨3,-3⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre0 : ∀ i, prepared (1 : Cb (⟨1,0⟩:G) ⟨53,41⟩) ⟨53,41⟩ ⟨-1335600212,-202586084⟩ (picked vs0 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject0 : ∀ i j, Arrives (picked vs0 i).w (picked vs0 j) → i=j := by
  apply injectTags _ (⟨9,33,19⟩ : Place 41) (⟨91,24,23⟩ : Place 101) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc0 : ∀ i : Fin 25, (test left ⟨53,41⟩ ⟨-1335600212,-202586084⟩ (picked vs0 i).w && test right ⟨53,41⟩ ⟨-1335600212,-202586084⟩ (picked vs0 i).w) = true → i.val ∈ [7] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut7 : Reject ⟨53,41⟩ ⟨-1335600212,-202586084⟩ (3*(picked vs0 ⟨7,by decide⟩).t) (picked vs0 ⟨7,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨-202586084,1335600212⟩ ⟨-348154476,493722868⟩ ⟨1,0⟩ _ ⟨⟨-470039818,-542838933⟩,⟨-56591237,458328997⟩,⟨696080967,-322490147⟩⟩ 114988
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨2,-1⟩:G)^5*(⟨20,7⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨2,-1⟩:G)^4*(⟨20,7⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (lost5 (p:=⟨2,-1⟩) (q:=⟨2,1⟩) (fromPrime (by decide)) (by decide) (cpCert ⟨-1,0⟩ (by decide)) (otherFive _ _) 4) (cpCert ⟨2,-4⟩ (by decide))) (loses (oddOk (p:=449) (n:=7) (j:=330370091551568033280) (m:=(⟨20,7⟩:G)^5) (by decide) (by decide) (by decide) ⟨20,7⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨1136873,1100978⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨-580,420⟩,⟨-616,-209⟩,⟨122,67⟩⟩ ⟨⟨-77,583⟩,⟨130,271⟩,⟨-545,217⟩⟩ ⟨⟨241,87⟩,⟨-839,33⟩,⟨-261,244⟩⟩ ⟨-901,-859⟩ ⟨272,-13⟩ ⟨-281,475⟩ (by decide +kernel))
  case hb => exact cpCert ⟨21704981,549487324⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny0 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨1,0⟩:G) ⟨53,41⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (1 : Cb (⟨1,0⟩:G) ⟨53,41⟩) ⟨53,41⟩ ⟨-1335600212,-202586084⟩ := by
  apply noExit φ S _ _ _ vs0 [7] inject0 pre0 loc0
  intro i hi
  simp at hi
  · obtain rfl : i = ⟨7,by decide⟩ := Fin.ext hi
    exact cut7
end F109
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma done109 (clh : Squarefree ((⟨1,0⟩:G)*⟨53,41⟩) → Short ⟨1,0⟩ ⟨53,41⟩) : ¬ bad ⟨53,41⟩ := by
  have he : Squarefree (⟨1,0⟩:G) := (by exact IsUnit.squarefree (Zsqrtd.norm_eq_one_iff.mp (by decide)))
  have hf : Squarefree (⟨53,41⟩:G) := (sfTwo ⟨1,-1⟩ ⟨6,47⟩ (by decide) (cp (by decide)) (by decide) (sfTwo ⟨2,-1⟩ ⟨-7,20⟩ (by decide) (cp (by decide)) (by decide) (sfPrime (by decide))))
  have hp : IsCoprime (⟨1,0⟩:G) ⟨53,41⟩ := (cp (by decide))
  have hh := clh (squarefree_mul_iff.mpr ⟨hp.isRelPrime,he,hf⟩)
  obtain ⟨K,_,_,φ,S⟩ := construct (by decide) he hf hp
    (lower hh (mul_ne_zero he.ne_zero hf.ne_zero))
  apply splitCase (e:=⟨1,0⟩) (f:=⟨53,41⟩) _ ⟨1,0⟩ ⟨2,1⟩ (by decide) (by decide)
    (by unfold multiple;decide)
  · exact F109.deny0 φ S
  · right;left;unfold multiple;decide
namespace F110
def vs0 : List (Rep ⟨1,0⟩ ⟨67,1⟩) := [⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-416,2153⟩,⟨-47,95⟩,⟨-10,376⟩⟩,⟨-32,-37⟩,⟨⟨-416,2153⟩,⟨-47,95⟩,⟨-10,376⟩⟩,⟨-7,29⟩⟩,⟨⟨⟨7724,14233⟩,⟨402,949⟩,⟨1446,3415⟩⟩,⟨-62,23⟩,⟨⟨7724,14233⟩,⟨402,949⟩,⟨1446,3415⟩⟩,⟨36,0⟩⟩,⟨⟨⟨1113,-654⟩,⟨-22,16⟩,⟨-137,-10⟩⟩,⟨62,-27⟩,⟨⟨1113,-654⟩,⟨-22,16⟩,⟨-137,-10⟩⟩,⟨29,8⟩⟩,⟨⟨⟨1478,-1749⟩,⟨110,40⟩,⟨-75,-32⟩⟩,⟨-25,72⟩,⟨⟨1478,-1749⟩,⟨110,40⟩,⟨-75,-32⟩⟩,⟨28,-27⟩⟩,⟨⟨⟨350,-1583⟩,⟨-162,47⟩,⟨333,662⟩⟩,⟨74,69⟩,⟨⟨350,-1583⟩,⟨-162,47⟩,⟨333,662⟩⟩,⟨20,72⟩⟩,⟨⟨⟨-18717,34812⟩,⟨-1113,2103⟩,⟨-4618,8566⟩⟩,⟨-69,-44⟩,⟨⟨-18717,34812⟩,⟨-1113,2103⟩,⟨-4618,8566⟩⟩,⟨-35,3⟩⟩,⟨⟨⟨5765,1312⟩,⟨-119,-472⟩,⟨-1305,877⟩⟩,⟨25,132⟩,⟨⟨5765,1312⟩,⟨-119,-472⟩,⟨-1305,877⟩⟩,⟨76,-72⟩⟩,⟨⟨⟨12627,-18222⟩,⟨351,1022⟩,⟨-4492,343⟩⟩,⟨47,-52⟩,⟨⟨12627,-18222⟩,⟨351,1022⟩,⟨-4492,343⟩⟩,⟨-13,30⟩⟩,⟨⟨⟨275,-1148⟩,⟨-65,25⟩,⟨187,222⟩⟩,⟨-38,-17⟩,⟨⟨275,-1148⟩,⟨-65,25⟩,⟨187,222⟩⟩,⟨4,-7⟩⟩,⟨⟨⟨1536,-1835⟩,⟨-557,177⟩,⟨1890,-254⟩⟩,⟨-8,3⟩,⟨⟨1536,-1835⟩,⟨-557,177⟩,⟨1890,-254⟩⟩,⟨4,0⟩⟩,⟨⟨⟨-1053,6234⟩,⟨-195,-356⟩,⟨1749,-391⟩⟩,⟨-151,20⟩,⟨⟨-1053,6234⟩,⟨-195,-356⟩,⟨1749,-391⟩⟩,⟨60,19⟩⟩,⟨⟨⟨-4771,448⟩,⟨149,235⟩,⟨564,-1063⟩⟩,⟨-48,25⟩,⟨⟨-4771,448⟩,⟨149,235⟩,⟨564,-1063⟩⟩,⟨-31,-10⟩⟩,⟨⟨⟨-1879,-8818⟩,⟨576,39⟩,⟨-1855,1984⟩⟩,⟨-95,-14⟩,⟨⟨-1879,-8818⟩,⟨576,39⟩,⟨-1855,1984⟩⟩,⟨28,-16⟩⟩,⟨⟨⟨4225,-9298⟩,⟨370,747⟩,⟨-3363,770⟩⟩,⟨51,40⟩,⟨⟨4225,-9298⟩,⟨370,747⟩,⟨-3363,770⟩⟩,⟨16,-9⟩⟩,⟨⟨⟨-287,472⟩,⟨-6,42⟩,⟨-50,331⟩⟩,⟨66,-19⟩,⟨⟨-287,472⟩,⟨-6,42⟩,⟨-50,331⟩⟩,⟨-7,-38⟩⟩,⟨⟨⟨4561,-1978⟩,⟨-92,-44⟩,⟨505,942⟩⟩,⟨-118,-43⟩,⟨⟨4561,-1978⟩,⟨-92,-44⟩,⟨505,942⟩⟩,⟨-1,52⟩⟩,⟨⟨⟨6484,2763⟩,⟨388,151⟩,⟨1542,670⟩⟩,⟨2,5⟩,⟨⟨6484,2763⟩,⟨388,151⟩,⟨1542,670⟩⟩,⟨-1,-2⟩⟩,⟨⟨⟨-45489,55672⟩,⟨-1543,-4241⟩,⟨17323,3479⟩⟩,⟨1,154⟩,⟨⟨-45489,55672⟩,⟨-1543,-4241⟩,⟨17323,3479⟩⟩,⟨-35,-47⟩⟩,⟨⟨⟨421,14⟩,⟨25,-2⟩,⟨96,-1⟩⟩,⟨13,8⟩,⟨⟨421,14⟩,⟨25,-2⟩,⟨96,-1⟩⟩,⟨0,-6⟩⟩,⟨⟨⟨-2138,-1991⟩,⟨173,-55⟩,⟨-176,705⟩⟩,⟨21,16⟩,⟨⟨-2138,-1991⟩,⟨173,-55⟩,⟨-176,705⟩⟩,⟨0,-14⟩⟩,⟨⟨⟨-91,-334⟩,⟨-5,-19⟩,⟨-25,-77⟩⟩,⟨-9,4⟩,⟨⟨-91,-334⟩,⟨-5,-19⟩,⟨-25,-77⟩⟩,⟨-1,-1⟩⟩,⟨⟨⟨-549,1772⟩,⟨16,-14⟩,⟨46,-310⟩⟩,⟨-53,52⟩,⟨⟨-549,1772⟩,⟨16,-14⟩,⟨46,-310⟩⟩,⟨6,29⟩⟩,⟨⟨⟨82,115⟩,⟨14,6⟩,⟨-64,-46⟩⟩,⟨26,9⟩,⟨⟨82,115⟩,⟨14,6⟩,⟨-64,-46⟩⟩,⟨14,17⟩⟩,⟨⟨⟨1539,978⟩,⟨15,-69⟩,⟨-466,22⟩⟩,⟨39,46⟩,⟨⟨1539,978⟩,⟨15,-69⟩,⟨-466,22⟩⟩,⟨-19,-7⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre0 : ∀ i, prepared (1 : Cb (⟨1,0⟩:G) ⟨67,1⟩) ⟨67,1⟩ ⟨1347117812,100710716⟩ (picked vs0 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject0 : ∀ i j, Arrives (picked vs0 i).w (picked vs0 j) → i=j := by
  apply injectTags _ (⟨9,21,29⟩ : Place 41) (⟨91,14,69⟩ : Place 101) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc0 : ∀ i : Fin 25, (test left ⟨67,1⟩ ⟨1347117812,100710716⟩ (picked vs0 i).w && test right ⟨67,1⟩ ⟨1347117812,100710716⟩ (picked vs0 i).w) = true → i.val ∈ [0] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut0 : Reject ⟨67,1⟩ ⟨1347117812,100710716⟩ (3*(picked vs0 ⟨0,by decide⟩).t) (picked vs0 ⟨0,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨1347117812,100710716⟩ ⟨558989268,-229139276⟩ ⟨1,0⟩ _ ⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩ 5757
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨2,1⟩:G)^5*(⟨20,7⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨2,1⟩:G)^4*(⟨20,7⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (lost5 (p:=⟨2,1⟩) (q:=⟨2,-1⟩) (fromPrime (by decide)) (by decide) (cpCert ⟨-1,0⟩ (by decide)) (special5 _ _) 4) (cpCert ⟨-4,2⟩ (by decide))) (loses (oddOk (p:=449) (n:=7) (j:=330370091551568033280) (m:=(⟨20,7⟩:G)^5) (by decide) (by decide) (by decide) ⟨20,7⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-352949,2597142⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (scalarRule _ _ (by decide))
  case hb => exact cpCert ⟨1,0⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny0 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨1,0⟩:G) ⟨67,1⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (1 : Cb (⟨1,0⟩:G) ⟨67,1⟩) ⟨67,1⟩ ⟨1347117812,100710716⟩ := by
  apply noExit φ S _ _ _ vs0 [0] inject0 pre0 loc0
  intro i hi
  simp at hi
  · obtain rfl : i = ⟨0,by decide⟩ := Fin.ext hi
    exact cut0
end F110
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma done110 (clh : Squarefree ((⟨1,0⟩:G)*⟨67,1⟩) → Short ⟨1,0⟩ ⟨67,1⟩) : ¬ bad ⟨67,1⟩ := by
  have he : Squarefree (⟨1,0⟩:G) := (by exact IsUnit.squarefree (Zsqrtd.norm_eq_one_iff.mp (by decide)))
  have hf : Squarefree (⟨67,1⟩:G) := (sfTwo ⟨1,-1⟩ ⟨33,34⟩ (by decide) (cp (by decide)) (by decide) (sfTwo ⟨2,1⟩ ⟨20,7⟩ (by decide) (cp (by decide)) (by decide) (sfPrime (by decide))))
  have hp : IsCoprime (⟨1,0⟩:G) ⟨67,1⟩ := (cp (by decide))
  have hh := clh (squarefree_mul_iff.mpr ⟨hp.isRelPrime,he,hf⟩)
  obtain ⟨K,_,_,φ,S⟩ := construct (by decide) he hf hp
    (lower hh (mul_ne_zero he.ne_zero hf.ne_zero))
  apply splitCase (e:=⟨1,0⟩) (f:=⟨67,1⟩) _ ⟨1,0⟩ ⟨1,2⟩ (by decide) (by decide)
    (by unfold multiple;decide)
  · exact F110.deny0 φ S
  · right;left;unfold multiple;decide
namespace F111
def vs0 : List (Rep ⟨1,0⟩ ⟨61,29⟩) := [⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-1350,693⟩,⟨64,5⟩,⟨219,-636⟩⟩,⟨-110,-7⟩,⟨⟨-1350,693⟩,⟨64,5⟩,⟨219,-636⟩⟩,⟨-44,-73⟩⟩,⟨⟨⟨-28226,-14101⟩,⟨1591,-1505⟩,⟨29,7503⟩⟩,⟨124,-105⟩,⟨⟨-28226,-14101⟩,⟨1591,-1505⟩,⟨29,7503⟩⟩,⟨81,-37⟩⟩,⟨⟨⟨-53003,26620⟩,⟨1443,-129⟩,⟨6204,-8943⟩⟩,⟨-16,-389⟩,⟨⟨-53003,26620⟩,⟨1443,-129⟩,⟨6204,-8943⟩⟩,⟨181,-221⟩⟩,⟨⟨⟨4321,-4374⟩,⟨77,387⟩,⟨-971,-388⟩⟩,⟨0,59⟩,⟨⟨4321,-4374⟩,⟨77,387⟩,⟨-971,-388⟩⟩,⟨14,7⟩⟩,⟨⟨⟨1588,201⟩,⟨69,17⟩,⟨-274,-261⟩⟩,⟨-95,44⟩,⟨⟨1588,201⟩,⟨69,17⟩,⟨-274,-261⟩⟩,⟨-30,14⟩⟩,⟨⟨⟨604,2489⟩,⟨-175,-4⟩,⟨458,-538⟩⟩,⟨-60,-19⟩,⟨⟨604,2489⟩,⟨-175,-4⟩,⟨458,-538⟩⟩,⟨8,29⟩⟩,⟨⟨⟨-492,2837⟩,⟨-231,-42⟩,⟨877,-522⟩⟩,⟨94,-39⟩,⟨⟨-492,2837⟩,⟨-231,-42⟩,⟨877,-522⟩⟩,⟨-76,-3⟩⟩,⟨⟨⟨7887,-1968⟩,⟨292,-261⟩,⟨991,-1492⟩⟩,⟨193,50⟩,⟨⟨7887,-1968⟩,⟨292,-261⟩,⟨991,-1492⟩⟩,⟨-38,42⟩⟩,⟨⟨⟨-843,-340⟩,⟨44,-48⟩,⟨11,219⟩⟩,⟨1,-4⟩,⟨⟨-843,-340⟩,⟨44,-48⟩,⟨11,219⟩⟩,⟨-1,0⟩⟩,⟨⟨⟨-30887,-11318⟩,⟨783,-1307⟩,⟨880,7114⟩⟩,⟨-151,174⟩,⟨⟨-30887,-11318⟩,⟨783,-1307⟩,⟨880,7114⟩⟩,⟨83,34⟩⟩,⟨⟨⟨1424,-875⟩,⟨86,-70⟩,⟨371,-316⟩⟩,⟨-5,42⟩,⟨⟨1424,-875⟩,⟨86,-70⟩,⟨371,-316⟩⟩,⟨-27,12⟩⟩,⟨⟨⟨-2801,-1414⟩,⟨63,177⟩,⟨582,-508⟩⟩,⟨19,10⟩,⟨⟨-2801,-1414⟩,⟨63,177⟩,⟨582,-508⟩⟩,⟨-6,8⟩⟩,⟨⟨⟨-23395,7012⟩,⟨1344,-2989⟩,⟨-2151,4780⟩⟩,⟨501,-356⟩,⟨⟨-23395,7012⟩,⟨1344,-2989⟩,⟨-2151,4780⟩⟩,⟨-90,-216⟩⟩,⟨⟨⟨-1411,3608⟩,⟨-173,-147⟩,⟨780,-225⟩⟩,⟨-56,-41⟩,⟨⟨-1411,3608⟩,⟨-173,-147⟩,⟨780,-225⟩⟩,⟨23,1⟩⟩,⟨⟨⟨-30278,-66003⟩,⟨-2915,-3130⟩,⟨-10030,-14010⟩⟩,⟨-26,301⟩,⟨⟨-30278,-66003⟩,⟨-2915,-3130⟩,⟨-10030,-14010⟩⟩,⟨-58,-3⟩⟩,⟨⟨⟨723,-1568⟩,⟨31,-103⟩,⟨133,-345⟩⟩,⟨-39,-10⟩,⟨⟨723,-1568⟩,⟨31,-103⟩,⟨133,-345⟩⟩,⟨10,-6⟩⟩,⟨⟨⟨-39526,11411⟩,⟨-3089,-234⟩,⟨-17439,18808⟩⟩,⟨206,1001⟩,⟨⟨-39526,11411⟩,⟨-3089,-234⟩,⟨-17439,18808⟩⟩,⟨105,-164⟩⟩,⟨⟨⟨-1785,2328⟩,⟨-191,-109⟩,⟨499,-269⟩⟩,⟨25,22⟩,⟨⟨-1785,2328⟩,⟨-191,-109⟩,⟨499,-269⟩⟩,⟨-16,4⟩⟩,⟨⟨⟨-2874,1217⟩,⟨-37,-195⟩,⟨686,408⟩⟩,⟨10,-13⟩,⟨⟨-2874,1217⟩,⟨-37,-195⟩,⟨686,408⟩⟩,⟨7,1⟩⟩,⟨⟨⟨-2001,2180⟩,⟨-14,161⟩,⟨-311,601⟩⟩,⟨71,-60⟩,⟨⟨-2001,2180⟩,⟨-14,161⟩,⟨-311,601⟩⟩,⟨77,6⟩⟩,⟨⟨⟨11352,13365⟩,⟨1342,14⟩,⟨2854,-364⟩⟩,⟨248,-133⟩,⟨⟨11352,13365⟩,⟨1342,14⟩,⟨2854,-364⟩⟩,⟨157,119⟩⟩,⟨⟨⟨-98,-407⟩,⟨-20,10⟩,⟨-63,36⟩⟩,⟨-43,18⟩,⟨⟨-98,-407⟩,⟨-20,10⟩,⟨-63,36⟩⟩,⟨1,-26⟩⟩,⟨⟨⟨8662,2325⟩,⟨-272,472⟩,⟨-810,-1990⟩⟩,⟨30,23⟩,⟨⟨8662,2325⟩,⟨-272,472⟩,⟨-810,-1990⟩⟩,⟨-9,-26⟩⟩,⟨⟨⟨-6,-4635⟩,⟨-114,-318⟩,⟨-24,-1448⟩⟩,⟨-110,7⟩,⟨⟨-6,-4635⟩,⟨-114,-318⟩,⟨-24,-1448⟩⟩,⟨-22,-3⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre0 : ∀ i, prepared (1 : Cb (⟨1,0⟩:G) ⟨61,29⟩) ⟨61,29⟩ ⟨-848593204,1120643404⟩ (picked vs0 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject0 : ∀ i j, Arrives (picked vs0 i).w (picked vs0 j) → i=j := by
  apply injectTags _ (⟨9,21,29⟩ : Place 41) (⟨10,33,29⟩ : Place 101) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc0 : ∀ i : Fin 25, (test left ⟨61,29⟩ ⟨-848593204,1120643404⟩ (picked vs0 i).w && test right ⟨61,29⟩ ⟨-848593204,1120643404⟩ (picked vs0 i).w) = true → i.val ∈ [5] := by decide +kernel
def vs1 : List (Rep ⟨1,0⟩ ⟨61,29⟩) := [⟨⟨⟨-6352,-12619⟩,⟨-327,918⟩,⟨3709,174⟩⟩,⟨102,-123⟩,⟨⟨-1,0⟩,⟨0,-1⟩,⟨0,0⟩⟩,⟨93,-23⟩⟩,⟨⟨⟨-12098,2555⟩,⟨23,-746⟩,⟨2351,1957⟩⟩,⟨-42,-27⟩,⟨⟨0,-1⟩,⟨1,1⟩,⟨0,0⟩⟩,⟨20,-12⟩⟩,⟨⟨⟨8054,-84825⟩,⟨4323,2223⟩,⟨-14809,9343⟩⟩,⟨-324,15⟩,⟨⟨1,-1⟩,⟨1,1⟩,⟨0,0⟩⟩,⟨70,-48⟩⟩,⟨⟨⟨-9152,-6767⟩,⟨97,654⟩,⟨2668,-1405⟩⟩,⟨138,-3⟩,⟨⟨1,0⟩,⟨-1,-1⟩,⟨0,0⟩⟩,⟨18,-19⟩⟩,⟨⟨⟨1606,2221⟩,⟨-138,46⟩,⟨156,-655⟩⟩,⟨39,-54⟩,⟨⟨1,0⟩,⟨-1,0⟩,⟨0,0⟩⟩,⟨11,27⟩⟩,⟨⟨⟨4972,9595⟩,⟨-475,-261⟩,⟨-3414,1075⟩⟩,⟨-333,-60⟩,⟨⟨1,0⟩,⟨1,0⟩,⟨0,0⟩⟩,⟨109,15⟩⟩,⟨⟨⟨-148777,-114972⟩,⟨8834,-7024⟩,⟨497,45528⟩⟩,⟨-102,63⟩,⟨⟨1,-1⟩,⟨0,1⟩,⟨0,0⟩⟩,⟨41,-9⟩⟩,⟨⟨⟨896,-701⟩,⟨-78,6⟩,⟨66,287⟩⟩,⟨-3,48⟩,⟨⟨0,1⟩,⟨-1,0⟩,⟨0,0⟩⟩,⟨0,5⟩⟩,⟨⟨⟨2694,-25649⟩,⟨1848,489⟩,⟨-4763,4843⟩⟩,⟨-150,117⟩,⟨⟨-1,-1⟩,⟨1,-1⟩,⟨0,0⟩⟩,⟨83,-18⟩⟩,⟨⟨⟨-10704,2853⟩,⟨-19,-670⟩,⟨2169,1631⟩⟩,⟨-24,-21⟩,⟨⟨0,0⟩,⟨-1,0⟩,⟨0,0⟩⟩,⟨9,14⟩⟩,⟨⟨⟨6223,-11460⟩,⟨81,-352⟩,⟨-606,-2673⟩⟩,⟨-63,60⟩,⟨⟨-1,1⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨13,-27⟩⟩,⟨⟨⟨3278,-989⟩,⟨-52,-41⟩,⟨-313,-19⟩⟩,⟨-126,-51⟩,⟨⟨0,1⟩,⟨-1,1⟩,⟨0,0⟩⟩,⟨-5,-12⟩⟩,⟨⟨⟨-8763,4840⟩,⟨-406,-340⟩,⟨904,402⟩⟩,⟨153,12⟩,⟨⟨-1,-1⟩,⟨0,-1⟩,⟨0,0⟩⟩,⟨79,96⟩⟩,⟨⟨⟨1945,-2136⟩,⟨-310,-270⟩,⟨-961,333⟩⟩,⟨93,-48⟩,⟨⟨-1,1⟩,⟨0,1⟩,⟨0,0⟩⟩,⟨0,-4⟩⟩,⟨⟨⟨5891,-4850⟩,⟨-286,229⟩,⟨428,-1327⟩⟩,⟨-45,-258⟩,⟨⟨0,1⟩,⟨-1,1⟩,⟨0,0⟩⟩,⟨4,42⟩⟩,⟨⟨⟨200914,160077⟩,⟨-12128,9617⟩,⟨35,-63064⟩⟩,⟨6,21⟩,⟨⟨-1,1⟩,⟨-1,1⟩,⟨0,0⟩⟩,⟨-9,5⟩⟩,⟨⟨⟨-486,13473⟩,⟨1036,451⟩,⟨1155,13⟩⟩,⟨-138,-213⟩,⟨⟨0,0⟩,⟨1,0⟩,⟨0,0⟩⟩,⟨111,-4⟩⟩,⟨⟨⟨16172,-17235⟩,⟨1035,919⟩,⟨-6981,381⟩⟩,⟨-18,-195⟩,⟨⟨1,-1⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨58,87⟩⟩,⟨⟨⟨57334,-143663⟩,⟨49,-8374⟩,⟨9540,-32145⟩⟩,⟨390,219⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨-27,-23⟩⟩,⟨⟨⟨-267,-2436⟩,⟨-138,127⟩,⟨472,353⟩⟩,⟨-45,42⟩,⟨⟨0,0⟩,⟨-1,-1⟩,⟨0,0⟩⟩,⟨10,-9⟩⟩,⟨⟨⟨-14588,-57⟩,⟨789,459⟩,⟨1063,-4657⟩⟩,⟨162,-177⟩,⟨⟨-1,1⟩,⟨-1,-1⟩,⟨0,0⟩⟩,⟨-116,-9⟩⟩,⟨⟨⟨8465,1396⟩,⟨218,544⟩,⟨2660,3470⟩⟩,⟨-27,-312⟩,⟨⟨0,1⟩,⟨-1,1⟩,⟨0,0⟩⟩,⟨-35,-60⟩⟩,⟨⟨⟨509,-590⟩,⟨14,10⟩,⟨245,71⟩⟩,⟨45,-42⟩,⟨⟨0,1⟩,⟨-1,1⟩,⟨0,0⟩⟩,⟨-11,24⟩⟩,⟨⟨⟨2631,-1036⟩,⟨164,121⟩,⟨-176,-133⟩⟩,⟨-21,120⟩,⟨⟨1,1⟩,⟨-1,-1⟩,⟨0,0⟩⟩,⟨66,-46⟩⟩,⟨⟨⟨980,-3045⟩,⟨-2,52⟩,⟨-730,857⟩⟩,⟨-111,-120⟩,⟨⟨1,-1⟩,⟨-1,1⟩,⟨0,0⟩⟩,⟨66,7⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre1 : ∀ i, prepared (obj ⟨1,0⟩ ⟨61,29⟩ ⟨1,1⟩ ⟨-848593204,1120643404⟩) ⟨61,29⟩ ⟨-848593204,1120643404⟩ (picked vs1 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject1 : ∀ i j, Arrives (picked vs1 i).w (picked vs1 j) → i=j := by
  apply injectTags _ (⟨9,21,29⟩ : Place 41) (⟨10,33,29⟩ : Place 101) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc1 : ∀ i : Fin 25, (test left ⟨61,29⟩ ⟨-848593204,1120643404⟩ (picked vs1 i).w && test right ⟨61,29⟩ ⟨-848593204,1120643404⟩ (picked vs1 i).w) = true → i.val ∈ [6] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut5 : Reject ⟨61,29⟩ ⟨-848593204,1120643404⟩ (3*(picked vs0 ⟨5,by decide⟩).t) (picked vs0 ⟨5,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨1120643404,848593204⟩ ⟨1120643404,848593204⟩ ⟨1,0⟩ _ ⟨⟨486048013,519475558⟩,⟨874514103,-10903016⟩,⟨328605732,622337519⟩⟩ 133357
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨45,-16⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨45,-16⟩:G)^5) (by decide) (by decide) (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=2281) (n:=7) (j:=146565676826933001357857088) (m:=(⟨45,-16⟩:G)^5) (by decide) (by decide) (by decide) ⟨45,-16⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨132592688,-175100532⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨-64,67⟩,⟨-760,-493⟩,⟨564,50⟩⟩ ⟨⟨574,277⟩,⟨203,-278⟩,⟨-821,107⟩⟩ ⟨⟨-435,-917⟩,⟨576,-277⟩,⟨-326,-1019⟩⟩ ⟨-354,218⟩ ⟨-139,-152⟩ ⟨107,-1382⟩ (by decide +kernel))
  case hb => exact cpCert ⟨-130100203,249444844⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut31 : Reject ⟨61,29⟩ ⟨-848593204,1120643404⟩ (3*(picked vs1 ⟨6,by decide⟩).t) (picked vs1 ⟨6,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨1120643404,848593204⟩ ⟨1120643404,848593204⟩ ⟨1,0⟩ _ ⟨⟨314035416,-15134179⟩,⟨427437435,570007872⟩,⟨71350969,116585206⟩⟩ 405676
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨45,-16⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨45,-16⟩:G)^5) (by decide) (by decide) (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=2281) (n:=7) (j:=146565676826933001357857088) (m:=(⟨45,-16⟩:G)^5) (by decide) (by decide) (by decide) ⟨45,-16⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨132592688,-175100532⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨409,-120⟩,⟨-150,-693⟩,⟨598,-258⟩⟩ ⟨⟨481,180⟩,⟨-777,597⟩,⟨703,142⟩⟩ ⟨⟨859,297⟩,⟨-542,172⟩,⟨-507,-197⟩⟩ ⟨140,-440⟩ ⟨-295,182⟩ ⟨-137,-100⟩ (by decide +kernel))
  case hb => exact cpCert ⟨499153253,582652300⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny0 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨1,0⟩:G) ⟨61,29⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (1 : Cb (⟨1,0⟩:G) ⟨61,29⟩) ⟨61,29⟩ ⟨-848593204,1120643404⟩ := by
  apply noExit φ S _ _ _ vs0 [5] inject0 pre0 loc0
  intro i hi
  simp at hi
  · obtain rfl : i = ⟨5,by decide⟩ := Fin.ext hi
    exact cut5
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny1 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨1,0⟩:G) ⟨61,29⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (obj ⟨1,0⟩ ⟨61,29⟩ ⟨1,1⟩ ⟨-848593204,1120643404⟩) ⟨61,29⟩ ⟨-848593204,1120643404⟩ := by
  apply noExit φ S _ _ _ vs1 [6] inject1 pre1 loc1
  intro i hi
  simp at hi
  · obtain rfl : i = ⟨6,by decide⟩ := Fin.ext hi
    exact cut31
end F111
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma done111 (clh : Squarefree ((⟨1,0⟩:G)*⟨61,29⟩) → Short ⟨1,0⟩ ⟨61,29⟩) : ¬ bad ⟨61,29⟩ := by
  have he : Squarefree (⟨1,0⟩:G) := (by exact IsUnit.squarefree (Zsqrtd.norm_eq_one_iff.mp (by decide)))
  have hf : Squarefree (⟨61,29⟩:G) := (sfTwo ⟨1,-1⟩ ⟨16,45⟩ (by decide) (cp (by decide)) (by decide) (sfPrime (by decide)))
  have hp : IsCoprime (⟨1,0⟩:G) ⟨61,29⟩ := (cp (by decide))
  have hh := clh (squarefree_mul_iff.mpr ⟨hp.isRelPrime,he,hf⟩)
  obtain ⟨K,_,_,φ,S⟩ := construct (by decide) he hf hp
    (lower hh (mul_ne_zero he.ne_zero hf.ne_zero))
  apply splitCase (e:=⟨1,0⟩) (f:=⟨61,29⟩) _ ⟨1,0⟩ ⟨1,1⟩ (by decide) (by decide)
    (by unfold multiple;decide)
  · exact F111.deny0 φ S
  · right; right; exact F111.deny1 φ S
namespace F112
def vs0 : List (Rep ⟨1,0⟩ ⟨59,33⟩) := [⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-3311,-6638⟩,⟨406,-39⟩,⟨-593,1358⟩⟩,⟨53,62⟩,⟨⟨-3311,-6638⟩,⟨406,-39⟩,⟨-593,1358⟩⟩,⟨-20,54⟩⟩,⟨⟨⟨-14256,-8535⟩,⟨650,-559⟩,⟨-107,4630⟩⟩,⟨44,-215⟩,⟨⟨-14256,-8535⟩,⟨650,-559⟩,⟨-107,4630⟩⟩,⟨-151,129⟩⟩,⟨⟨⟨-14212,-17545⟩,⟨-1401,12⟩,⟨-2509,-1016⟩⟩,⟨-90,131⟩,⟨⟨-14212,-17545⟩,⟨-1401,12⟩,⟨-2509,-1016⟩⟩,⟨-9,39⟩⟩,⟨⟨⟨216,-2307⟩,⟨-70,95⟩,⟨390,234⟩⟩,⟨-14,11⟩,⟨⟨216,-2307⟩,⟨-70,95⟩,⟨390,234⟩⟩,⟨5,8⟩⟩,⟨⟨⟨2234,641⟩,⟨-77,-117⟩,⟨-337,458⟩⟩,⟨-11,6⟩,⟨⟨2234,641⟩,⟨-77,-117⟩,⟨-337,458⟩⟩,⟨4,-1⟩⟩,⟨⟨⟨11,1270⟩,⟨-79,-11⟩,⟨224,-212⟩⟩,⟨-5,-2⟩,⟨⟨11,1270⟩,⟨-79,-11⟩,⟨224,-212⟩⟩,⟨1,1⟩⟩,⟨⟨⟨347,258⟩,⟨26,12⟩,⟨90,74⟩⟩,⟨-1,-26⟩,⟨⟨347,258⟩,⟨26,12⟩,⟨90,74⟩⟩,⟨11,5⟩⟩,⟨⟨⟨-38,337⟩,⟨-25,-4⟩,⟨47,-45⟩⟩,⟨-26,-9⟩,⟨⟨-38,337⟩,⟨-25,-4⟩,⟨47,-45⟩⟩,⟨-3,-18⟩⟩,⟨⟨⟨486,3211⟩,⟨94,178⟩,⟨230,767⟩⟩,⟨-13,-30⟩,⟨⟨486,3211⟩,⟨94,178⟩,⟨230,767⟩⟩,⟨6,-7⟩⟩,⟨⟨⟨-3911,1270⟩,⟨108,-256⟩,⟨-1333,-940⟩⟩,⟨-194,-11⟩,⟨⟨-3911,1270⟩,⟨108,-256⟩,⟨-1333,-940⟩⟩,⟨-21,-38⟩⟩,⟨⟨⟨-1621,-2220⟩,⟨-27,182⟩,⟨654,-79⟩⟩,⟨35,42⟩,⟨⟨-1621,-2220⟩,⟨-27,182⟩,⟨654,-79⟩⟩,⟨1,-16⟩⟩,⟨⟨⟨-14120,-23691⟩,⟨-477,-842⟩,⟨-4113,-1781⟩⟩,⟨-80,111⟩,⟨⟨-14120,-23691⟩,⟨-477,-842⟩,⟨-4113,-1781⟩⟩,⟨33,-56⟩⟩,⟨⟨⟨-651,-290⟩,⟨48,-36⟩,⟨-47,153⟩⟩,⟨1,-26⟩,⟨⟨-651,-290⟩,⟨48,-36⟩,⟨-47,153⟩⟩,⟨3,-8⟩⟩,⟨⟨⟨6346,-29541⟩,⟨-329,-1776⟩,⟨57,-7707⟩⟩,⟨-82,93⟩,⟨⟨6346,-29541⟩,⟨-329,-1776⟩,⟨57,-7707⟩⟩,⟨45,18⟩⟩,⟨⟨⟨-7198,6837⟩,⟨600,-30⟩,⟨-968,-2240⟩⟩,⟨26,-25⟩,⟨⟨-7198,6837⟩,⟨600,-30⟩,⟨-968,-2240⟩⟩,⟨-3,12⟩⟩,⟨⟨⟨-2345,5842⟩,⟨332,-175⟩,⟨-1123,-1045⟩⟩,⟨35,22⟩,⟨⟨-2345,5842⟩,⟨332,-175⟩,⟨-1123,-1045⟩⟩,⟨-3,15⟩⟩,⟨⟨⟨-1870,-1441⟩,⟨-4,120⟩,⟨598,-198⟩⟩,⟨42,-35⟩,⟨⟨-1870,-1441⟩,⟨-4,120⟩,⟨598,-198⟩⟩,⟨-10,17⟩⟩,⟨⟨⟨-1035,804⟩,⟨-60,-27⟩,⟨142,109⟩⟩,⟨-35,56⟩,⟨⟨-1035,804⟩,⟨-60,-27⟩,⟨142,109⟩⟩,⟨-25,1⟩⟩,⟨⟨⟨-2259,1200⟩,⟨-42,-150⟩,⟨562,247⟩⟩,⟨10,-7⟩,⟨⟨-2259,1200⟩,⟨-42,-150⟩,⟨562,247⟩⟩,⟨4,3⟩⟩,⟨⟨⟨-1084,-995⟩,⟨-80,-34⟩,⟨-302,-186⟩⟩,⟨20,3⟩,⟨⟨-1084,-995⟩,⟨-80,-34⟩,⟨-302,-186⟩⟩,⟨0,-1⟩⟩,⟨⟨⟨-3613,-8024⟩,⟨-153,467⟩,⟨2280,-126⟩⟩,⟨-97,-72⟩,⟨⟨-3613,-8024⟩,⟨-153,467⟩,⟨2280,-126⟩⟩,⟨-24,-74⟩⟩,⟨⟨⟨-1737,510⟩,⟨102,47⟩,⟨44,-450⟩⟩,⟨-25,-4⟩,⟨⟨-1737,510⟩,⟨102,47⟩,⟨44,-450⟩⟩,⟨-11,2⟩⟩,⟨⟨⟨-903,316⟩,⟨58,8⟩,⟨-23,-283⟩⟩,⟨21,-16⟩,⟨⟨-903,316⟩,⟨58,8⟩,⟨-23,-283⟩⟩,⟨-3,-10⟩⟩,⟨⟨⟨859,-1836⟩,⟨20,-104⟩,⟨190,-495⟩⟩,⟨46,31⟩,⟨⟨859,-1836⟩,⟨20,-104⟩,⟨190,-495⟩⟩,⟨21,-16⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre0 : ∀ i, prepared (1 : Cb (⟨1,0⟩:G) ⟨59,33⟩) ⟨59,33⟩ ⟨-1171806316,787532988⟩ (picked vs0 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject0 : ∀ i j, Arrives (picked vs0 i).w (picked vs0 j) → i=j := by
  apply injectTags _ (⟨32,4,2⟩ : Place 41) (⟨10,45,67⟩ : Place 101) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc0 : ∀ i : Fin 25, (test left ⟨59,33⟩ ⟨-1171806316,787532988⟩ (picked vs0 i).w && test right ⟨59,33⟩ ⟨-1171806316,787532988⟩ (picked vs0 i).w) = true → i.val ∈ [] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny0 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨1,0⟩:G) ⟨59,33⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (1 : Cb (⟨1,0⟩:G) ⟨59,33⟩) ⟨59,33⟩ ⟨-1171806316,787532988⟩ := by
  apply noExit φ S _ _ _ vs0 [] inject0 pre0 loc0
  intro i hi
  simp at hi
end F112
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma done112 (clh : Squarefree ((⟨1,0⟩:G)*⟨59,33⟩) → Short ⟨1,0⟩ ⟨59,33⟩) : ¬ bad ⟨59,33⟩ := by
  have he : Squarefree (⟨1,0⟩:G) := (by exact IsUnit.squarefree (Zsqrtd.norm_eq_one_iff.mp (by decide)))
  have hf : Squarefree (⟨59,33⟩:G) := (sfTwo ⟨1,-1⟩ ⟨13,46⟩ (by decide) (cp (by decide)) (by decide) (sfTwo ⟨2,-1⟩ ⟨-4,21⟩ (by decide) (cp (by decide)) (by decide) (sfPrime (by decide))))
  have hp : IsCoprime (⟨1,0⟩:G) ⟨59,33⟩ := (cp (by decide))
  have hh := clh (squarefree_mul_iff.mpr ⟨hp.isRelPrime,he,hf⟩)
  obtain ⟨K,_,_,φ,S⟩ := construct (by decide) he hf hp
    (lower hh (mul_ne_zero he.ne_zero hf.ne_zero))
  apply splitCase (e:=⟨1,0⟩) (f:=⟨59,33⟩) _ ⟨1,0⟩ ⟨2,0⟩ (by decide) (by decide)
    (by unfold multiple;decide)
  · exact F112.deny0 φ S
  · right;left;unfold multiple;decide
namespace F113
def vs0 : List (Rep ⟨1,0⟩ ⟨67,9⟩) := [⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-2281,350⟩,⟨27,1⟩,⟨-310,-521⟩⟩,⟨50,7⟩,⟨⟨-2281,350⟩,⟨27,1⟩,⟨-310,-521⟩⟩,⟨-12,-16⟩⟩,⟨⟨⟨2980,1677⟩,⟨569,350⟩,⟨299,1416⟩⟩,⟨-140,-193⟩,⟨⟨2980,1677⟩,⟨569,350⟩,⟨299,1416⟩⟩,⟨-59,-66⟩⟩,⟨⟨⟨-9408,-5147⟩,⟨17,-486⟩,⟨-427,505⟩⟩,⟨128,107⟩,⟨⟨-9408,-5147⟩,⟨17,-486⟩,⟨-427,505⟩⟩,⟨20,-60⟩⟩,⟨⟨⟨-14896,5079⟩,⟨740,558⟩,⟨687,-3808⟩⟩,⟨-49,-34⟩,⟨⟨-14896,5079⟩,⟨740,558⟩,⟨687,-3808⟩⟩,⟨-26,14⟩⟩,⟨⟨⟨908,-2973⟩,⟨139,-116⟩,⟨677,-950⟩⟩,⟨82,-37⟩,⟨⟨908,-2973⟩,⟨139,-116⟩,⟨677,-950⟩⟩,⟨0,-31⟩⟩,⟨⟨⟨1690,-1357⟩,⟨30,127⟩,⟨-507,-175⟩⟩,⟨-10,-7⟩,⟨⟨1690,-1357⟩,⟨30,127⟩,⟨-507,-175⟩⟩,⟨1,-3⟩⟩,⟨⟨⟨600,99⟩,⟨29,-3⟩,⟨155,-20⟩⟩,⟨5,-14⟩,⟨⟨600,99⟩,⟨29,-3⟩,⟨155,-20⟩⟩,⟨2,-7⟩⟩,⟨⟨⟨32729,-18860⟩,⟨387,2733⟩,⟨-11518,-4907⟩⟩,⟨410,-193⟩,⟨⟨32729,-18860⟩,⟨387,2733⟩,⟨-11518,-4907⟩⟩,⟨-109,-6⟩⟩,⟨⟨⟨-16668,2267⟩,⟨689,744⟩,⟨1396,-3886⟩⟩,⟨-18,17⟩,⟨⟨-16668,2267⟩,⟨689,744⟩,⟨1396,-3886⟩⟩,⟨-12,4⟩⟩,⟨⟨⟨461,8076⟩,⟨87,476⟩,⟨187,1932⟩⟩,⟨-3,70⟩,⟨⟨461,8076⟩,⟨87,476⟩,⟨187,1932⟩⟩,⟨14,-15⟩⟩,⟨⟨⟨-9877,6140⟩,⟨628,253⟩,⟨-135,-2729⟩⟩,⟨27,80⟩,⟨⟨-9877,6140⟩,⟨628,253⟩,⟨-135,-2729⟩⟩,⟨15,45⟩⟩,⟨⟨⟨1286,1703⟩,⟨-31,-35⟩,⟨-260,-214⟩⟩,⟨70,-31⟩,⟨⟨1286,1703⟩,⟨-31,-35⟩,⟨-260,-214⟩⟩,⟨23,8⟩⟩,⟨⟨⟨-1488,415⟩,⟨72,59⟩,⟨78,-371⟩⟩,⟨0,-1⟩,⟨⟨-1488,415⟩,⟨72,59⟩,⟨78,-371⟩⟩,⟨0,0⟩⟩,⟨⟨⟨1700,-657⟩,⟨-1,119⟩,⟨-384,-263⟩⟩,⟨31,30⟩,⟨⟨1700,-657⟩,⟨-1,119⟩,⟨-384,-263⟩⟩,⟨20,-11⟩⟩,⟨⟨⟨-782,-1045⟩,⟨-25,74⟩,⟨314,-50⟩⟩,⟨10,11⟩,⟨⟨-782,-1045⟩,⟨-25,74⟩,⟨314,-50⟩⟩,⟨-6,-5⟩⟩,⟨⟨⟨945,-86⟩,⟨12,-14⟩,⟨-68,34⟩⟩,⟨-47,42⟩,⟨⟨945,-86⟩,⟨12,-14⟩,⟨-68,34⟩⟩,⟨1,-6⟩⟩,⟨⟨⟨-1215,-94⟩,⟨36,-64⟩,⟨141,264⟩⟩,⟨0,-1⟩,⟨⟨-1215,-94⟩,⟨36,-64⟩,⟨141,264⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-851,1080⟩,⟨7,-43⟩,⟨156,-90⟩⟩,⟨-35,-28⟩,⟨⟨-851,1080⟩,⟨7,-43⟩,⟨156,-90⟩⟩,⟨15,6⟩⟩,⟨⟨⟨-1694,311⟩,⟨73,73⟩,⟨123,-400⟩⟩,⟨7,-10⟩,⟨⟨-1694,311⟩,⟨73,73⟩,⟨123,-400⟩⟩,⟨5,-4⟩⟩,⟨⟨⟨1857,-28⟩,⟨-25,170⟩,⟨-430,-678⟩⟩,⟨-79,-50⟩,⟨⟨1857,-28⟩,⟨-25,170⟩,⟨-430,-678⟩⟩,⟨-39,17⟩⟩,⟨⟨⟨-10528,227⟩,⟨256,-581⟩,⟨1437,2152⟩⟩,⟨-18,17⟩,⟨⟨-10528,227⟩,⟨256,-581⟩,⟨1437,2152⟩⟩,⟨11,3⟩⟩,⟨⟨⟨980,-2363⟩,⟨160,159⟩,⟨668,-13⟩⟩,⟨-166,15⟩,⟨⟨980,-2363⟩,⟨160,159⟩,⟨668,-13⟩⟩,⟨-70,29⟩⟩,⟨⟨⟨-4424,2839⟩,⟨-83,-363⟩,⟨1275,305⟩⟩,⟨14,-45⟩,⟨⟨-4424,2839⟩,⟨-83,-363⟩,⟨1275,305⟩⟩,⟨23,-13⟩⟩,⟨⟨⟨-3719,-1412⟩,⟨-237,-64⟩,⟨-926,-315⟩⟩,⟨35,24⟩,⟨⟨-3719,-1412⟩,⟨-237,-64⟩,⟨-926,-315⟩⟩,⟨21,1⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre0 : ∀ i, prepared (1 : Cb (⟨1,0⟩:G) ⟨67,9⟩) ⟨67,9⟩ ⟨1108705012,874134684⟩ (picked vs0 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject0 : ∀ i j, Arrives (picked vs0 i).w (picked vs0 j) → i=j := by
  apply injectTags _ (⟨32,9,3⟩ : Place 41) (⟨10,54,16⟩ : Place 101) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc0 : ∀ i : Fin 25, (test left ⟨67,9⟩ ⟨1108705012,874134684⟩ (picked vs0 i).w && test right ⟨67,9⟩ ⟨1108705012,874134684⟩ (picked vs0 i).w) = true → i.val ∈ [] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny0 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨1,0⟩:G) ⟨67,9⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (1 : Cb (⟨1,0⟩:G) ⟨67,9⟩) ⟨67,9⟩ ⟨1108705012,874134684⟩ := by
  apply noExit φ S _ _ _ vs0 [] inject0 pre0 loc0
  intro i hi
  simp at hi
end F113
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma done113 (clh : Squarefree ((⟨1,0⟩:G)*⟨67,9⟩) → Short ⟨1,0⟩ ⟨67,9⟩) : ¬ bad ⟨67,9⟩ := by
  have he : Squarefree (⟨1,0⟩:G) := (by exact IsUnit.squarefree (Zsqrtd.norm_eq_one_iff.mp (by decide)))
  have hf : Squarefree (⟨67,9⟩:G) := (sfTwo ⟨1,-1⟩ ⟨29,38⟩ (by decide) (cp (by decide)) (by decide) (sfTwo ⟨2,-1⟩ ⟨4,21⟩ (by decide) (cp (by decide)) (by decide) (sfPrime (by decide))))
  have hp : IsCoprime (⟨1,0⟩:G) ⟨67,9⟩ := (cp (by decide))
  have hh := clh (squarefree_mul_iff.mpr ⟨hp.isRelPrime,he,hf⟩)
  obtain ⟨K,_,_,φ,S⟩ := construct (by decide) he hf hp
    (lower hh (mul_ne_zero he.ne_zero hf.ne_zero))
  apply splitCase (e:=⟨1,0⟩) (f:=⟨67,9⟩) _ ⟨1,0⟩ ⟨1,0⟩ (by decide) (by decide)
    (by unfold multiple;decide)
  · exact F113.deny0 φ S
  · right;left;unfold multiple;decide
end ST.Cb
