import Mathlib
import Conjectures.GaussianBeal.SeventeenTwice.STLocal
namespace ST.Cb
open NumberField
namespace F21
def vs0 : List (Rep ⟨1,0⟩ ⟨29,29⟩) := [⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-257,-522⟩,⟨-2,51⟩,⟨163,-40⟩⟩,⟨13,0⟩,⟨⟨-257,-522⟩,⟨-2,51⟩,⟨163,-40⟩⟩,⟨-5,-8⟩⟩,⟨⟨⟨3472,757⟩,⟨-272,-238⟩,⟨-377,1093⟩⟩,⟨-60,-41⟩,⟨⟨3472,757⟩,⟨-272,-238⟩,⟨-377,1093⟩⟩,⟨8,15⟩⟩,⟨⟨⟨-3734,11⟩,⟨-43,-418⟩,⟨1223,901⟩⟩,⟨-14,125⟩,⟨⟨-3734,11⟩,⟨-43,-418⟩,⟨1223,901⟩⟩,⟨65,8⟩⟩,⟨⟨⟨-1530,-3219⟩,⟨-234,-165⟩,⟨-672,-736⟩⟩,⟨20,-29⟩,⟨⟨-1530,-3219⟩,⟨-234,-165⟩,⟨-672,-736⟩⟩,⟨1,3⟩⟩,⟨⟨⟨5984,2313⟩,⟨-317,-409⟩,⟨-1013,1491⟩⟩,⟨-2,-55⟩,⟨⟨5984,2313⟩,⟨-317,-409⟩,⟨-1013,1491⟩⟩,⟨-9,-3⟩⟩,⟨⟨⟨-1685,-1888⟩,⟨-195,-67⟩,⟨-605,-387⟩⟩,⟨1,-30⟩,⟨⟨-1685,-1888⟩,⟨-195,-67⟩,⟨-605,-387⟩⟩,⟨6,14⟩⟩,⟨⟨⟨-257,522⟩,⟨2,51⟩,⟨-40,163⟩⟩,⟨13,0⟩,⟨⟨-257,522⟩,⟨2,51⟩,⟨-40,163⟩⟩,⟨8,8⟩⟩,⟨⟨⟨-196,2567⟩,⟨-1,278⟩,⟨-385,478⟩⟩,⟨90,-53⟩,⟨⟨-196,2567⟩,⟨-1,278⟩,⟨-385,478⟩⟩,⟨-23,3⟩⟩,⟨⟨⟨-221,-528⟩,⟨38,-1⟩,⟨-93,94⟩⟩,⟨-25,28⟩,⟨⟨-221,-528⟩,⟨38,-1⟩,⟨-93,94⟩⟩,⟨25,3⟩⟩,⟨⟨⟨-528,-221⟩,⟨1,-38⟩,⟨93,94⟩⟩,⟨-28,25⟩,⟨⟨-528,-221⟩,⟨1,-38⟩,⟨93,94⟩⟩,⟨28,6⟩⟩,⟨⟨⟨-5763,0⟩,⟨0,133⟩,⟨-852,-852⟩⟩,⟨-73,0⟩,⟨⟨-5763,0⟩,⟨0,133⟩,⟨-852,-852⟩⟩,⟨-3,0⟩⟩,⟨⟨⟨361,386⟩,⟨-10,-43⟩,⟨-133,73⟩⟩,⟨-5,8⟩,⟨⟨361,386⟩,⟨-10,-43⟩,⟨-133,73⟩⟩,⟨1,-4⟩⟩,⟨⟨⟨-953,2314⟩,⟨-84,-37⟩,⟨420,-435⟩⟩,⟨-77,-38⟩,⟨⟨-953,2314⟩,⟨-84,-37⟩,⟨420,-435⟩⟩,⟨-33,18⟩⟩,⟨⟨⟨-3693,-2⟩,⟨74,140⟩,⟨913,-809⟩⟩,⟨11,6⟩,⟨⟨-3693,-2⟩,⟨74,140⟩,⟨913,-809⟩⟩,⟨-2,-5⟩⟩,⟨⟨⟨190,-1435⟩,⟨-169,-101⟩,⟨-127,36⟩⟩,⟨97,12⟩,⟨⟨190,-1435⟩,⟨-169,-101⟩,⟨-127,36⟩⟩,⟨-25,-14⟩⟩,⟨⟨⟨11,-3734⟩,⟨418,43⟩,⟨-1223,901⟩⟩,⟨-125,14⟩,⟨⟨11,-3734⟩,⟨418,43⟩,⟨-1223,901⟩⟩,⟨-65,8⟩⟩,⟨⟨⟨-5984,2313⟩,⟨-317,409⟩,⟨-1491,1013⟩⟩,⟨2,-55⟩,⟨⟨-5984,2313⟩,⟨-317,409⟩,⟨-1491,1013⟩⟩,⟨-9,3⟩⟩,⟨⟨⟨-386,-361⟩,⟨-43,-10⟩,⟨-133,-73⟩⟩,⟨8,-5⟩,⟨⟨-386,-361⟩,⟨-43,-10⟩,⟨-133,-73⟩⟩,⟨-1,-4⟩⟩,⟨⟨⟨112,443⟩,⟨27,31⟩,⟨51,120⟩⟩,⟨-15,4⟩,⟨⟨112,443⟩,⟨27,31⟩,⟨51,120⟩⟩,⟨6,7⟩⟩,⟨⟨⟨-2314,953⟩,⟨-37,-84⟩,⟨420,435⟩⟩,⟨-38,-77⟩,⟨⟨-2314,953⟩,⟨-37,-84⟩,⟨420,435⟩⟩,⟨33,18⟩⟩,⟨⟨⟨16263,4734⟩,⟨1318,-336⟩,⟨4656,265⟩⟩,⟨-94,75⟩,⟨⟨16263,4734⟩,⟨1318,-336⟩,⟨4656,265⟩⟩,⟨-84,-37⟩⟩,⟨⟨⟨-33,0⟩,⟨0,-7⟩,⟨7,7⟩⟩,⟨-13,0⟩,⟨⟨-33,0⟩,⟨0,-7⟩,⟨7,7⟩⟩,⟨-6,0⟩⟩,⟨⟨⟨-3219,-1530⟩,⟨165,234⟩,⟨672,-736⟩⟩,⟨29,-20⟩,⟨⟨-3219,-1530⟩,⟨165,234⟩,⟨672,-736⟩⟩,⟨-1,3⟩⟩,⟨⟨⟨-1888,-1685⟩,⟨67,195⟩,⟨605,-387⟩⟩,⟨30,-1⟩,⟨⟨-1888,-1685⟩,⟨67,195⟩,⟨605,-387⟩⟩,⟨-6,14⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre0 : ∀ i, prepared (1 : Cb (⟨1,0⟩:G) ⟨29,29⟩) ⟨29,29⟩ ⟨-82044596,-82044596⟩ (picked vs0 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject0 : ∀ i j, Arrives (picked vs0 i).w (picked vs0 j) → i=j := by
  apply injectTags _ (⟨32,9,38⟩ : Place 41) (⟨228,18,166⟩ : Place 281) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc0 : ∀ i : Fin 25, (test left ⟨29,29⟩ ⟨-82044596,-82044596⟩ (picked vs0 i).w && test right ⟨29,29⟩ ⟨-82044596,-82044596⟩ (picked vs0 i).w) = true → i.val ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24] := by decide +kernel
def vs1 : List (Rep ⟨1,0⟩ ⟨29,29⟩) := [⟨⟨⟨4402,2851⟩,⟨419,213⟩,⟨1754,1220⟩⟩,⟨-66,129⟩,⟨⟨0,-1⟩,⟨1,-1⟩,⟨0,0⟩⟩,⟨60,-34⟩⟩,⟨⟨⟨1439,5868⟩,⟨166,-444⟩,⟨-1696,-165⟩⟩,⟨-84,15⟩,⟨⟨-1,-1⟩,⟨0,-1⟩,⟨0,0⟩⟩,⟨3,13⟩⟩,⟨⟨⟨1766,-5165⟩,⟨-294,344⟩,⟨1531,851⟩⟩,⟨30,57⟩,⟨⟨1,0⟩,⟨1,1⟩,⟨0,0⟩⟩,⟨-27,37⟩⟩,⟨⟨⟨34376,88019⟩,⟨-289,-5526⟩,⟨-23461,9867⟩⟩,⟨-630,-177⟩,⟨⟨0,1⟩,⟨0,-1⟩,⟨0,0⟩⟩,⟨181,120⟩⟩,⟨⟨⟨-982,-5135⟩,⟨381,-68⟩,⟨-666,1249⟩⟩,⟨-12,45⟩,⟨⟨1,0⟩,⟨-1,0⟩,⟨0,0⟩⟩,⟨-34,24⟩⟩,⟨⟨⟨-55142,56205⟩,⟨-4385,-4555⟩,⟨23033,951⟩⟩,⟨-240,81⟩,⟨⟨1,1⟩,⟨0,-1⟩,⟨0,0⟩⟩,⟨182,54⟩⟩,⟨⟨⟨-6770,-10331⟩,⟨-959,99⟩,⟨-2639,-4734⟩⟩,⟨-351,96⟩,⟨⟨0,-1⟩,⟨0,1⟩,⟨0,0⟩⟩,⟨40,102⟩⟩,⟨⟨⟨263,10442⟩,⟨452,747⟩,⟨776,2835⟩⟩,⟨-81,-6⟩,⟨⟨0,1⟩,⟨0,-1⟩,⟨0,0⟩⟩,⟨-26,-24⟩⟩,⟨⟨⟨-107,-7576⟩,⟨-543,-438⟩,⟨-869,-1266⟩⟩,⟨-111,30⟩,⟨⟨-1,0⟩,⟨0,1⟩,⟨0,0⟩⟩,⟨12,50⟩⟩,⟨⟨⟨-877,-582⟩,⟨4,-52⟩,⟨-254,-448⟩⟩,⟨-57,-42⟩,⟨⟨-1,-1⟩,⟨1,1⟩,⟨0,0⟩⟩,⟨12,-4⟩⟩,⟨⟨⟨2606,-1887⟩,⟨307,-9⟩,⟨317,588⟩⟩,⟨-75,132⟩,⟨⟨-1,-1⟩,⟨0,-1⟩,⟨0,0⟩⟩,⟨-6,70⟩⟩,⟨⟨⟨-374,833⟩,⟨-30,-19⟩,⟨243,47⟩⟩,⟨12,-27⟩,⟨⟨-1,0⟩,⟨1,0⟩,⟨0,0⟩⟩,⟨-4,6⟩⟩,⟨⟨⟨4555,9124⟩,⟨764,-760⟩,⟨-1196,-953⟩⟩,⟨-186,81⟩,⟨⟨0,-1⟩,⟨-1,1⟩,⟨0,0⟩⟩,⟨2,84⟩⟩,⟨⟨⟨34115,12340⟩,⟨-818,2325⟩,⟨-5295,-7897⟩⟩,⟨153,-222⟩,⟨⟨1,0⟩,⟨1,0⟩,⟨0,0⟩⟩,⟨13,75⟩⟩,⟨⟨⟨-11071,6756⟩,⟨1452,572⟩,⟨918,-1440⟩⟩,⟨297,132⟩,⟨⟨-1,-1⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨79,-51⟩⟩,⟨⟨⟨347,-1400⟩,⟨-8,57⟩,⟨108,236⟩⟩,⟨45,-24⟩,⟨⟨1,0⟩,⟨1,0⟩,⟨0,0⟩⟩,⟨19,12⟩⟩,⟨⟨⟨3902,3225⟩,⟨-29,410⟩,⟨-203,-601⟩⟩,⟨78,-33⟩,⟨⟨-1,-1⟩,⟨1,1⟩,⟨0,0⟩⟩,⟨-39,-1⟩⟩,⟨⟨⟨337,534⟩,⟨50,-7⟩,⟨237,86⟩⟩,⟨15,36⟩,⟨⟨1,1⟩,⟨1,0⟩,⟨0,0⟩⟩,⟨-1,12⟩⟩,⟨⟨⟨1952,228371⟩,⟨9266,-16581⟩,⟨-64207,-15828⟩⟩,⟨-180,147⟩,⟨⟨0,1⟩,⟨0,-1⟩,⟨0,0⟩⟩,⟨13,-6⟩⟩,⟨⟨⟨7844,6305⟩,⟨-148,807⟩,⟨-466,-1506⟩⟩,⟨-54,75⟩,⟨⟨0,1⟩,⟨0,-1⟩,⟨0,0⟩⟩,⟨-32,-15⟩⟩,⟨⟨⟨-4402,-27463⟩,⟨-1520,2662⟩,⟨10616,5237⟩⟩,⟨-471,0⟩,⟨⟨0,1⟩,⟨1,-1⟩,⟨0,0⟩⟩,⟨62,-54⟩⟩,⟨⟨⟨720,-1327⟩,⟨-146,182⟩,⟨524,11⟩⟩,⟨75,24⟩,⟨⟨1,-1⟩,⟨1,-1⟩,⟨0,0⟩⟩,⟨-6,17⟩⟩,⟨⟨⟨-4589,-3558⟩,⟨714,148⟩,⟨-279,-621⟩⟩,⟨-117,-150⟩,⟨⟨1,1⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨13,0⟩⟩,⟨⟨⟨-23265,-1276⟩,⟨1146,2959⟩,⟨5472,-12226⟩⟩,⟨-165,174⟩,⟨⟨1,-1⟩,⟨1,0⟩,⟨0,0⟩⟩,⟨117,-52⟩⟩,⟨⟨⟨23314,-4973⟩,⟨1562,-1202⟩,⟨5715,-2769⟩⟩,⟨-102,-75⟩,⟨⟨0,-1⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨-9,7⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre1 : ∀ i, prepared (obj ⟨1,0⟩ ⟨29,29⟩ ⟨2,1⟩ ⟨-82044596,-82044596⟩) ⟨29,29⟩ ⟨-82044596,-82044596⟩ (picked vs1 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject1 : ∀ i j, Arrives (picked vs1 i).w (picked vs1 j) → i=j := by
  apply injectTags _ (⟨32,9,38⟩ : Place 41) (⟨228,18,166⟩ : Place 281) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc1 : ∀ i : Fin 25, (test left ⟨29,29⟩ ⟨-82044596,-82044596⟩ (picked vs1 i).w && test right ⟨29,29⟩ ⟨-82044596,-82044596⟩ (picked vs1 i).w) = true → i.val ∈ [0, 8, 11, 19, 22] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut0 : Reject ⟨29,29⟩ ⟨-82044596,-82044596⟩ (3*(picked vs0 ⟨0,by decide⟩).t) (picked vs0 ⟨0,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨-82044596,82044596⟩ ⟨-82044596,82044596⟩ ⟨1,0⟩ _ ⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩ 5757
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨5,2⟩:G)^5*(⟨5,-2⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨5,2⟩:G)^5*(⟨5,-2⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,2⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-18,1790⟩ (by decide))) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,-2⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-786,-2610⟩ (by decide)))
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
lemma cut1 : Reject ⟨29,29⟩ ⟨-82044596,-82044596⟩ (3*(picked vs0 ⟨1,by decide⟩).t) (picked vs0 ⟨1,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨-82044596,82044596⟩ ⟨-82044596,82044596⟩ ⟨1,0⟩ _ ⟨⟨15586566,-47704449⟩,⟨-18693766,-8547174⟩,⟨23941199,-20357780⟩⟩ 54111
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨5,2⟩:G)^5*(⟨5,-2⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨5,2⟩:G)^5*(⟨5,-2⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,2⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-18,1790⟩ (by decide))) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,-2⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-786,-2610⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨95,-131⟩,⟨-93,-335⟩,⟨251,87⟩⟩ ⟨⟨411,-54⟩,⟨-119,-81⟩,⟨-148,225⟩⟩ ⟨⟨319,36⟩,⟨-32,143⟩,⟨384,-253⟩⟩ ⟨-27,4⟩ ⟨-97,19⟩ ⟨-265,112⟩ (by decide +kernel))
  case hb => exact cpCert ⟨36986609,0⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut2 : Reject ⟨29,29⟩ ⟨-82044596,-82044596⟩ (3*(picked vs0 ⟨2,by decide⟩).t) (picked vs0 ⟨2,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨-82044596,82044596⟩ ⟨-82044596,82044596⟩ ⟨-60,-41⟩ _ ⟨⟨34835780,3660136403⟩,⟨-861294242,-2707775630⟩,⟨2312176767,-1740273259⟩⟩ 148058
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨5,2⟩:G)^5*(⟨5,-2⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨5,2⟩:G)^5*(⟨5,-2⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,2⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-18,1790⟩ (by decide))) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,-2⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-786,-2610⟩ (by decide)))
  case boosted =>
    unfold boost
    refine ⟨cpCert ⟨5,-44⟩ (by decide +kernel),.inr ⟨divCert (by decide +kernel),
      cpCert ⟨-1130387,-390303⟩ (by decide +kernel),divCert (by decide +kernel),
      divCert (by decide +kernel),divCert (by decide +kernel)⟩⟩
  case cut => exact (rule _ _ _ ⟨⟨1511,11⟩,⟨486,-853⟩,⟨-109,-42⟩⟩ ⟨⟨26,-492⟩,⟨2004,31⟩,⟨1475,-41⟩⟩ ⟨⟨-140,-332⟩,⟨-637,99⟩,⟨2098,-534⟩⟩ ⟨-465,521⟩ ⟨584,-860⟩ ⟨776,-309⟩ (by decide +kernel))
  case hb => exact cpCert ⟨32830745,27451640⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut3 : Reject ⟨29,29⟩ ⟨-82044596,-82044596⟩ (3*(picked vs0 ⟨3,by decide⟩).t) (picked vs0 ⟨3,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨-82044596,82044596⟩ ⟨-82044596,82044596⟩ ⟨-14,125⟩ _ ⟨⟨-1479860830,-5618825897⟩,⟨-299330975,-2596645762⟩,⟨-1016807390,6885575342⟩⟩ 171038
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨5,2⟩:G)^5*(⟨5,-2⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨5,2⟩:G)^5*(⟨5,-2⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,2⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-18,1790⟩ (by decide))) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,-2⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-786,-2610⟩ (by decide)))
  case boosted =>
    unfold boost
    refine ⟨cpCert ⟨-44,-43⟩ (by decide +kernel),.inr ⟨divCert (by decide +kernel),
      cpCert ⟨-3303532,-5973608⟩ (by decide +kernel),divCert (by decide +kernel),
      divCert (by decide +kernel),divCert (by decide +kernel)⟩⟩
  case cut => exact (rule _ _ _ ⟨⟨-529,-1826⟩,⟨1646,855⟩,⟨-64,-14⟩⟩ ⟨⟨1055,941⟩,⟨35,-593⟩,⟨1642,-858⟩⟩ ⟨⟨695,1473⟩,⟨949,45⟩,⟨-1976,217⟩⟩ ⟨286,-437⟩ ⟨-539,132⟩ ⟨874,1364⟩ (by decide +kernel))
  case hb => exact cpCert ⟨-48022511,42142272⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut4 : Reject ⟨29,29⟩ ⟨-82044596,-82044596⟩ (3*(picked vs0 ⟨4,by decide⟩).t) (picked vs0 ⟨4,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨-82044596,82044596⟩ ⟨-82044596,82044596⟩ ⟨20,-29⟩ _ ⟨⟨49912620,1739613227⟩,⟨-558270310,-506279757⟩,⟨1900497185,-236247093⟩⟩ 109244
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨5,2⟩:G)^5*(⟨5,-2⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨5,2⟩:G)^5*(⟨5,-2⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,2⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-18,1790⟩ (by decide))) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,-2⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-786,-2610⟩ (by decide)))
  case boosted =>
    unfold boost
    refine ⟨cpCert ⟨-13,10⟩ (by decide +kernel),.inr ⟨divCert (by decide +kernel),
      cpCert ⟨-2711,93406⟩ (by decide +kernel),divCert (by decide +kernel),
      divCert (by decide +kernel),divCert (by decide +kernel)⟩⟩
  case cut => exact (rule _ _ _ ⟨⟨-225,-32⟩,⟨578,-621⟩,⟨611,522⟩⟩ ⟨⟨-1443,-328⟩,⟨-97,914⟩,⟨670,66⟩⟩ ⟨⟨1192,767⟩,⟨-642,875⟩,⟨791,183⟩⟩ ⟨153,-144⟩ ⟨-625,-688⟩ ⟨555,-165⟩ (by decide +kernel))
  case hb => exact cpCert ⟨17879009,0⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut5 : Reject ⟨29,29⟩ ⟨-82044596,-82044596⟩ (3*(picked vs0 ⟨5,by decide⟩).t) (picked vs0 ⟨5,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨-82044596,82044596⟩ ⟨-82044596,82044596⟩ ⟨-2,-55⟩ _ ⟨⟨981569236,2427928503⟩,⟨1985001369,-954946953⟩,⟨-1503188167,2719015893⟩⟩ 139818
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨5,2⟩:G)^5*(⟨5,-2⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨5,2⟩:G)^5*(⟨5,-2⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,2⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-18,1790⟩ (by decide))) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,-2⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-786,-2610⟩ (by decide)))
  case boosted =>
    unfold boost
    refine ⟨cpCert ⟨-5,13⟩ (by decide +kernel),.inr ⟨divCert (by decide +kernel),
      cpCert ⟨-490531,142094⟩ (by decide +kernel),divCert (by decide +kernel),
      divCert (by decide +kernel),divCert (by decide +kernel)⟩⟩
  case cut => exact (rule _ _ _ ⟨⟨-1466,1188⟩,⟨-28,-146⟩,⟨311,85⟩⟩ ⟨⟨-1008,-182⟩,⟨600,-1601⟩,⟨-1038,-213⟩⟩ ⟨⟨-819,-247⟩,⟨104,1316⟩,⟨-808,1041⟩⟩ ⟨-805,334⟩ ⟨-803,-1152⟩ ⟨-412,-361⟩ (by decide +kernel))
  case hb => exact cpCert ⟨55018869,-8712236⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut6 : Reject ⟨29,29⟩ ⟨-82044596,-82044596⟩ (3*(picked vs0 ⟨6,by decide⟩).t) (picked vs0 ⟨6,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨-82044596,82044596⟩ ⟨-82044596,82044596⟩ ⟨1,0⟩ _ ⟨⟨28837971,-30789068⟩,⟨-59297909,14359357⟩,⟨31924019,6358769⟩⟩ 85264
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨5,2⟩:G)^5*(⟨5,-2⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨5,2⟩:G)^5*(⟨5,-2⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,2⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-18,1790⟩ (by decide))) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,-2⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-786,-2610⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨60,236⟩,⟨104,223⟩,⟨-194,-181⟩⟩ ⟨⟨-335,-213⟩,⟨93,279⟩,⟨-286,-155⟩⟩ ⟨⟨240,-172⟩,⟨234,267⟩,⟨290,49⟩⟩ ⟨-51,117⟩ ⟨98,315⟩ ⟨-87,174⟩ (by decide +kernel))
  case hb => exact cpCert ⟨98691837,3863908⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut7 : Reject ⟨29,29⟩ ⟨-82044596,-82044596⟩ (3*(picked vs0 ⟨7,by decide⟩).t) (picked vs0 ⟨7,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨-82044596,82044596⟩ ⟨-82044596,82044596⟩ ⟨1,0⟩ _ ⟨⟨15586566,47704449⟩,⟨18693766,-8547174⟩,⟨-20357780,23941199⟩⟩ 54111
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨5,2⟩:G)^5*(⟨5,-2⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨5,2⟩:G)^5*(⟨5,-2⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,2⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-18,1790⟩ (by decide))) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,-2⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-786,-2610⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨-131,95⟩,⟨335,93⟩,⟨251,-87⟩⟩ ⟨⟨-54,411⟩,⟨81,119⟩,⟨-148,-225⟩⟩ ⟨⟨36,319⟩,⟨-143,32⟩,⟨384,253⟩⟩ ⟨27,4⟩ ⟨97,19⟩ ⟨265,112⟩ (by decide +kernel))
  case hb => exact cpCert ⟨36986609,0⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut8 : Reject ⟨29,29⟩ ⟨-82044596,-82044596⟩ (3*(picked vs0 ⟨8,by decide⟩).t) (picked vs0 ⟨8,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨-82044596,82044596⟩ ⟨-82044596,82044596⟩ ⟨90,-53⟩ _ ⟨⟨2112416815,6185716494⟩,⟨4654503686,679763610⟩,⟨770925805,-3196310818⟩⟩ 163959
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨5,2⟩:G)^5*(⟨5,-2⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨5,2⟩:G)^5*(⟨5,-2⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,2⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-18,1790⟩ (by decide))) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,-2⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-786,-2610⟩ (by decide)))
  case boosted =>
    unfold boost
    refine ⟨cpCert ⟨-1,-38⟩ (by decide +kernel),.inr ⟨divCert (by decide +kernel),
      cpCert ⟨-1708423,709702⟩ (by decide +kernel),divCert (by decide +kernel),
      divCert (by decide +kernel),divCert (by decide +kernel)⟩⟩
  case cut => exact (rule _ _ _ ⟨⟨200,38⟩,⟨794,142⟩,⟨1116,-190⟩⟩ ⟨⟨1219,-1279⟩,⟨1291,-298⟩,⟨-1703,1043⟩⟩ ⟨⟨2179,586⟩,⟨170,-2199⟩,⟨473,768⟩⟩ ⟨-179,-298⟩ ⟨458,-1714⟩ ⟨168,-562⟩ (by decide +kernel))
  case hb => exact cpCert ⟨46079365,-448660⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut9 : Reject ⟨29,29⟩ ⟨-82044596,-82044596⟩ (3*(picked vs0 ⟨9,by decide⟩).t) (picked vs0 ⟨9,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨-82044596,82044596⟩ ⟨-82044596,82044596⟩ ⟨1,0⟩ _ ⟨⟨44952996,30128007⟩,⟨3850792,-19999334⟩,⟨-19519131,-196824⟩⟩ 73043
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨5,2⟩:G)^5*(⟨5,-2⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨5,2⟩:G)^5*(⟨5,-2⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,2⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-18,1790⟩ (by decide))) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,-2⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-786,-2610⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨229,-226⟩,⟨-181,-148⟩,⟨-370,35⟩⟩ ⟨⟨-431,106⟩,⟨30,-119⟩,⟨112,133⟩⟩ ⟨⟨218,-199⟩,⟨-115,-503⟩,⟨225,8⟩⟩ ⟨-131,-121⟩ ⟨92,237⟩ ⟨-19,8⟩ (by decide +kernel))
  case hb => exact cpCert ⟨-67890391,-10785568⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut10 : Reject ⟨29,29⟩ ⟨-82044596,-82044596⟩ (3*(picked vs0 ⟨10,by decide⟩).t) (picked vs0 ⟨10,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨-82044596,82044596⟩ ⟨-82044596,82044596⟩ ⟨1,0⟩ _ ⟨⟨-16580451,31405440⟩,⟨-44873090,21022964⟩,⟨20314325,-40030280⟩⟩ 73043
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨5,2⟩:G)^5*(⟨5,-2⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨5,2⟩:G)^5*(⟨5,-2⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,2⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-18,1790⟩ (by decide))) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,-2⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-786,-2610⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨-226,229⟩,⟨148,181⟩,⟨-370,-35⟩⟩ ⟨⟨-106,431⟩,⟨-119,30⟩,⟨-112,133⟩⟩ ⟨⟨199,-218⟩,⟨-503,-115⟩,⟨-225,8⟩⟩ ⟨128,150⟩ ⟨-19,68⟩ ⟨-65,-231⟩ (by decide +kernel))
  case hb => exact cpCert ⟨-50747879,6356944⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut11 : Reject ⟨29,29⟩ ⟨-82044596,-82044596⟩ (3*(picked vs0 ⟨11,by decide⟩).t) (picked vs0 ⟨11,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨-82044596,82044596⟩ ⟨-82044596,82044596⟩ ⟨-73,0⟩ _ ⟨⟨-984876921,0⟩,⟨0,-5955729857⟩,⟨2983526173,2983526173⟩⟩ 210817
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨5,2⟩:G)^5*(⟨5,-2⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨5,2⟩:G)^5*(⟨5,-2⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,2⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-18,1790⟩ (by decide))) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,-2⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-786,-2610⟩ (by decide)))
  case boosted =>
    unfold boost
    refine ⟨cpCert ⟨-20,-20⟩ (by decide +kernel),.inr ⟨divCert (by decide +kernel),
      cpCert ⟨-1094788,0⟩ (by decide +kernel),divCert (by decide +kernel),
      divCert (by decide +kernel),divCert (by decide +kernel)⟩⟩
  case cut => exact (rule _ _ _ ⟨⟨573,0⟩,⟨0,-909⟩,⟨233,-233⟩⟩ ⟨⟨1155,1155⟩,⟨-419,419⟩,⟨-148,0⟩⟩ ⟨⟨745,745⟩,⟨950,-950⟩,⟨-4149,0⟩⟩ ⟨-383,-383⟩ ⟨0,153⟩ ⟨0,-3134⟩ (by decide +kernel))
  case hb => exact cpCert ⟨96187753,0⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut12 : Reject ⟨29,29⟩ ⟨-82044596,-82044596⟩ (3*(picked vs0 ⟨12,by decide⟩).t) (picked vs0 ⟨12,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨-82044596,82044596⟩ ⟨-82044596,82044596⟩ ⟨1,0⟩ _ ⟨⟨-14227653,-45318386⟩,⟨35856564,-12714487⟩,⟨-1817394,36038348⟩⟩ 39462
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨5,2⟩:G)^5*(⟨5,-2⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨5,2⟩:G)^5*(⟨5,-2⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,2⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-18,1790⟩ (by decide))) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,-2⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-786,-2610⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨-171,390⟩,⟨152,-261⟩,⟨68,-42⟩⟩ ⟨⟨-90,-82⟩,⟨-380,56⟩,⟨303,153⟩⟩ ⟨⟨408,0⟩,⟨150,228⟩,⟨296,-133⟩⟩ ⟨-184,-104⟩ ⟨269,-8⟩ ⟨-49,-33⟩ (by decide +kernel))
  case hb => exact cpCert ⟨-18427083,56647876⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut13 : Reject ⟨29,29⟩ ⟨-82044596,-82044596⟩ (3*(picked vs0 ⟨13,by decide⟩).t) (picked vs0 ⟨13,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨-82044596,82044596⟩ ⟨-82044596,82044596⟩ ⟨-77,-38⟩ _ ⟨⟨-4418049964,249422727⟩,⟨-2786870562,606205456⟩,⟨-1856569414,-1411956377⟩⟩ 142654
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨5,2⟩:G)^5*(⟨5,-2⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨5,2⟩:G)^5*(⟨5,-2⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,2⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-18,1790⟩ (by decide))) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,-2⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-786,-2610⟩ (by decide)))
  case boosted =>
    unfold boost
    refine ⟨cpCert ⟨22,14⟩ (by decide +kernel),.inr ⟨divCert (by decide +kernel),
      cpCert ⟨1855079,48427⟩ (by decide +kernel),divCert (by decide +kernel),
      divCert (by decide +kernel),divCert (by decide +kernel)⟩⟩
  case cut => exact (rule _ _ _ ⟨⟨-1684,517⟩,⟨-819,-1038⟩,⟨-358,-147⟩⟩ ⟨⟨-387,847⟩,⟨740,-1244⟩,⟨-1383,831⟩⟩ ⟨⟨-356,154⟩,⟨1542,1049⟩,⟨1122,722⟩⟩ ⟨1000,389⟩ ⟨358,173⟩ ⟨-241,-684⟩ (by decide +kernel))
  case hb => exact cpCert ⟨15240961,-44061520⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut14 : Reject ⟨29,29⟩ ⟨-82044596,-82044596⟩ (3*(picked vs0 ⟨14,by decide⟩).t) (picked vs0 ⟨14,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨-82044596,82044596⟩ ⟨-82044596,82044596⟩ ⟨11,6⟩ _ ⟨⟨473037027,-757496670⟩,⟨132760114,461085362⟩,⟨-675276053,-81291675⟩⟩ 181823
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨5,2⟩:G)^5*(⟨5,-2⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨5,2⟩:G)^5*(⟨5,-2⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,2⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-18,1790⟩ (by decide))) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,-2⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-786,-2610⟩ (by decide)))
  case boosted =>
    unfold boost
    refine ⟨cpCert ⟨2,-2⟩ (by decide +kernel),.inr ⟨divCert (by decide +kernel),
      cpCert ⟨5404919,454217⟩ (by decide +kernel),divCert (by decide +kernel),
      divCert (by decide +kernel),divCert (by decide +kernel)⟩⟩
  case cut => exact (rule _ _ _ ⟨⟨241,-233⟩,⟨553,-294⟩,⟨-309,-40⟩⟩ ⟨⟨667,-1283⟩,⟨-266,659⟩,⟨-85,-34⟩⟩ ⟨⟨355,129⟩,⟨-836,14⟩,⟨-1045,364⟩⟩ ⟨-237,-52⟩ ⟨404,920⟩ ⟨-729,325⟩ (by decide +kernel))
  case hb => exact cpCert ⟨105719697,11885784⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut15 : Reject ⟨29,29⟩ ⟨-82044596,-82044596⟩ (3*(picked vs0 ⟨15,by decide⟩).t) (picked vs0 ⟨15,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨-82044596,82044596⟩ ⟨-82044596,82044596⟩ ⟨97,12⟩ _ ⟨⟨4830255495,450242916⟩,⟨4084359459,875379724⟩,⟨-5450905333,-504508220⟩⟩ 144430
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨5,2⟩:G)^5*(⟨5,-2⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨5,2⟩:G)^5*(⟨5,-2⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,2⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-18,1790⟩ (by decide))) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,-2⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-786,-2610⟩ (by decide)))
  case boosted =>
    unfold boost
    refine ⟨cpCert ⟨-47,14⟩ (by decide +kernel),.inr ⟨divCert (by decide +kernel),
      cpCert ⟨-530972,-681676⟩ (by decide +kernel),divCert (by decide +kernel),
      divCert (by decide +kernel),divCert (by decide +kernel)⟩⟩
  case cut => exact (rule _ _ _ ⟨⟨-80,147⟩,⟨829,135⟩,⟨-985,-1362⟩⟩ ⟨⟨-1759,-421⟩,⟨-1400,1095⟩,⟨399,230⟩⟩ ⟨⟨2072,1577⟩,⟨-846,138⟩,⟨-1042,-887⟩⟩ ⟨14,-1093⟩ ⟨1129,996⟩ ⟨-17,-1549⟩ (by decide +kernel))
  case hb => exact cpCert ⟨-48115739,-10118516⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut16 : Reject ⟨29,29⟩ ⟨-82044596,-82044596⟩ (3*(picked vs0 ⟨16,by decide⟩).t) (picked vs0 ⟨16,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨-82044596,82044596⟩ ⟨-82044596,82044596⟩ ⟨-125,14⟩ _ ⟨⟨-1746505767,-596052250⟩,⟨1017221190,-1468532567⟩,⟨4998549634,-2329520926⟩⟩ 171038
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨5,2⟩:G)^5*(⟨5,-2⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨5,2⟩:G)^5*(⟨5,-2⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,2⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-18,1790⟩ (by decide))) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,-2⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-786,-2610⟩ (by decide)))
  case boosted =>
    unfold boost
    refine ⟨cpCert ⟨-43,-44⟩ (by decide +kernel),.inr ⟨divCert (by decide +kernel),
      cpCert ⟨-5973608,-3303532⟩ (by decide +kernel),divCert (by decide +kernel),
      divCert (by decide +kernel),divCert (by decide +kernel)⟩⟩
  case cut => exact (rule _ _ _ ⟨⟨1826,529⟩,⟨855,1646⟩,⟨64,-14⟩⟩ ⟨⟨-941,-1055⟩,⟨-593,35⟩,⟨-1642,-858⟩⟩ ⟨⟨-1473,-695⟩,⟨45,949⟩,⟨1976,217⟩⟩ ⟨127,-40⟩ ⟨-569,-400⟩ ⟨626,726⟩ (by decide +kernel))
  case hb => exact cpCert ⟨-103675719,-13510936⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut17 : Reject ⟨29,29⟩ ⟨-82044596,-82044596⟩ (3*(picked vs0 ⟨17,by decide⟩).t) (picked vs0 ⟨17,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨-82044596,82044596⟩ ⟨-82044596,82044596⟩ ⟨2,-55⟩ _ ⟨⟨-3612928140,-335791305⟩,⟨189180425,1383324033⟩,⟨544834099,-3841459153⟩⟩ 139818
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨5,2⟩:G)^5*(⟨5,-2⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨5,2⟩:G)^5*(⟨5,-2⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,2⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-18,1790⟩ (by decide))) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,-2⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-786,-2610⟩ (by decide)))
  case boosted =>
    unfold boost
    refine ⟨cpCert ⟨13,-5⟩ (by decide +kernel),.inr ⟨divCert (by decide +kernel),
      cpCert ⟨490531,142094⟩ (by decide +kernel),divCert (by decide +kernel),
      divCert (by decide +kernel),divCert (by decide +kernel)⟩⟩
  case cut => exact (rule _ _ _ ⟨⟨1188,-1466⟩,⟨146,28⟩,⟨311,-85⟩⟩ ⟨⟨182,1008⟩,⟨-1601,600⟩,⟨1038,-213⟩⟩ ⟨⟨247,819⟩,⟨1316,104⟩,⟨808,1041⟩⟩ ⟨-85,980⟩ ⟨-1318,-861⟩ ⟨-10,-849⟩ (by decide +kernel))
  case hb => exact cpCert ⟨-13996571,-8712236⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut18 : Reject ⟨29,29⟩ ⟨-82044596,-82044596⟩ (3*(picked vs0 ⟨18,by decide⟩).t) (picked vs0 ⟨18,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨-82044596,82044596⟩ ⟨-82044596,82044596⟩ ⟨1,0⟩ _ ⟨⟨-34738802,-16215061⟩,⟨25676883,48818960⟩,⟨-4983950,-42839692⟩⟩ 39462
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨5,2⟩:G)^5*(⟨5,-2⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨5,2⟩:G)^5*(⟨5,-2⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,2⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-18,1790⟩ (by decide))) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,-2⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-786,-2610⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨390,-171⟩,⟨261,-152⟩,⟨68,42⟩⟩ ⟨⟨82,90⟩,⟨56,-380⟩,⟨-303,153⟩⟩ ⟨⟨0,408⟩,⟨-228,-150⟩,⟨296,133⟩⟩ ⟨37,-28⟩ ⟨-158,-167⟩ ⟨-334,184⟩ (by decide +kernel))
  case hb => exact cpCert ⟨-4885571,43106364⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut19 : Reject ⟨29,29⟩ ⟨-82044596,-82044596⟩ (3*(picked vs0 ⟨19,by decide⟩).t) (picked vs0 ⟨19,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨-82044596,82044596⟩ ⟨-82044596,82044596⟩ ⟨1,0⟩ _ ⟨⟨-47798729,-17064200⟩,⟨-13496603,2804178⟩,⟨-53588155,-6124272⟩⟩ 56766
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨5,2⟩:G)^5*(⟨5,-2⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨5,2⟩:G)^5*(⟨5,-2⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,2⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-18,1790⟩ (by decide))) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,-2⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-786,-2610⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨-106,-16⟩,⟨-207,-134⟩,⟨-79,-116⟩⟩ ⟨⟨414,17⟩,⟨-411,-119⟩,⟨187,82⟩⟩ ⟨⟨-280,139⟩,⟨-290,95⟩,⟨460,120⟩⟩ ⟨-6,-134⟩ ⟨62,220⟩ ⟨-53,108⟩ (by decide +kernel))
  case hb => exact cpCert ⟨-98457167,2351616⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut20 : Reject ⟨29,29⟩ ⟨-82044596,-82044596⟩ (3*(picked vs0 ⟨20,by decide⟩).t) (picked vs0 ⟨20,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨-82044596,82044596⟩ ⟨-82044596,82044596⟩ ⟨-38,-77⟩ _ ⟨⟨2617274143,2847760772⟩,⟨3402205032,3108565634⟩,⟨-365887778,-1015612305⟩⟩ 142654
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨5,2⟩:G)^5*(⟨5,-2⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨5,2⟩:G)^5*(⟨5,-2⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,2⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-18,1790⟩ (by decide))) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,-2⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-786,-2610⟩ (by decide)))
  case boosted =>
    unfold boost
    refine ⟨cpCert ⟨14,22⟩ (by decide +kernel),.inr ⟨divCert (by decide +kernel),
      cpCert ⟨-48427,-1855079⟩ (by decide +kernel),divCert (by decide +kernel),
      divCert (by decide +kernel),divCert (by decide +kernel)⟩⟩
  case cut => exact (rule _ _ _ ⟨⟨517,-1684⟩,⟨1038,819⟩,⟨-358,147⟩⟩ ⟨⟨-847,387⟩,⟨-1244,740⟩,⟨1383,831⟩⟩ ⟨⟨154,-356⟩,⟨-1049,-1542⟩,⟨1122,-722⟩⟩ ⟨814,83⟩ ⟨-1048,-117⟩ ⟨-176,-987⟩ (by decide +kernel))
  case hb => exact cpCert ⟨-23550371,-5270188⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut21 : Reject ⟨29,29⟩ ⟨-82044596,-82044596⟩ (3*(picked vs0 ⟨21,by decide⟩).t) (picked vs0 ⟨21,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨-82044596,82044596⟩ ⟨-82044596,82044596⟩ ⟨-94,75⟩ _ ⟨⟨4466138572,-430127919⟩,⟨-6767851991,1380011390⟩,⟨393706182,2663058705⟩⟩ 206833
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨5,2⟩:G)^5*(⟨5,-2⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨5,2⟩:G)^5*(⟨5,-2⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,2⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-18,1790⟩ (by decide))) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,-2⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-786,-2610⟩ (by decide)))
  case boosted =>
    unfold boost
    refine ⟨cpCert ⟨-22,-31⟩ (by decide +kernel),.inr ⟨divCert (by decide +kernel),
      cpCert ⟨-3445713,-20848787⟩ (by decide +kernel),divCert (by decide +kernel),
      divCert (by decide +kernel),divCert (by decide +kernel)⟩⟩
  case cut => exact (rule _ _ _ ⟨⟨933,-951⟩,⟨17,2149⟩,⟨-436,162⟩⟩ ⟨⟨39,-1748⟩,⟨-117,268⟩,⟨1165,-783⟩⟩ ⟨⟨-988,813⟩,⟨722,1812⟩,⟨1402,697⟩⟩ ⟨1444,-157⟩ ⟨518,114⟩ ⟨126,-934⟩ (by decide +kernel))
  case hb => exact cpCert ⟨-25072875,-45522364⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut22 : Reject ⟨29,29⟩ ⟨-82044596,-82044596⟩ (3*(picked vs0 ⟨22,by decide⟩).t) (picked vs0 ⟨22,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨-82044596,82044596⟩ ⟨-82044596,82044596⟩ ⟨1,0⟩ _ ⟨⟨47390489,0⟩,⟨0,34622819⟩,⟨-2366898,-2366898⟩⟩ 35586
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨5,2⟩:G)^5*(⟨5,-2⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨5,2⟩:G)^5*(⟨5,-2⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,2⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-18,1790⟩ (by decide))) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,-2⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-786,-2610⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨-262,-262⟩,⟨-98,98⟩,⟨80,0⟩⟩ ⟨⟨0,87⟩,⟨431,0⟩,⟨37,37⟩⟩ ⟨⟨161,161⟩,⟨-121,121⟩,⟨691,0⟩⟩ ⟨0,195⟩ ⟨115,-115⟩ ⟨0,-22⟩ (by decide +kernel))
  case hb => exact cpCert ⟨4035689,0⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut23 : Reject ⟨29,29⟩ ⟨-82044596,-82044596⟩ (3*(picked vs0 ⟨23,by decide⟩).t) (picked vs0 ⟨23,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨-82044596,82044596⟩ ⟨-82044596,82044596⟩ ⟨29,-20⟩ _ ⟨⟨-1980691131,1111436484⟩,⟨-1308244249,-2003593634⟩,⟨-1179759947,-560840695⟩⟩ 109244
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨5,2⟩:G)^5*(⟨5,-2⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨5,2⟩:G)^5*(⟨5,-2⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,2⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-18,1790⟩ (by decide))) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,-2⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-786,-2610⟩ (by decide)))
  case boosted =>
    unfold boost
    refine ⟨cpCert ⟨10,-13⟩ (by decide +kernel),.inr ⟨divCert (by decide +kernel),
      cpCert ⟨93406,-2711⟩ (by decide +kernel),divCert (by decide +kernel),
      divCert (by decide +kernel),divCert (by decide +kernel)⟩⟩
  case cut => exact (rule _ _ _ ⟨⟨32,225⟩,⟨-621,578⟩,⟨-611,522⟩⟩ ⟨⟨328,1443⟩,⟨914,-97⟩,⟨-670,66⟩⟩ ⟨⟨-767,-1192⟩,⟨875,-642⟩,⟨-791,183⟩⟩ ⟨-165,-634⟩ ⟨-814,850⟩ ⟨134,-385⟩ (by decide +kernel))
  case hb => exact cpCert ⟨20511149,2632140⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut24 : Reject ⟨29,29⟩ ⟨-82044596,-82044596⟩ (3*(picked vs0 ⟨24,by decide⟩).t) (picked vs0 ⟨24,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨-82044596,82044596⟩ ⟨-82044596,82044596⟩ ⟨1,0⟩ _ ⟨⟨-32695476,-30744379⟩,⟨-22746687,55381655⟩,⟨-34663529,31924019⟩⟩ 85264
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨5,2⟩:G)^5*(⟨5,-2⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨5,2⟩:G)^5*(⟨5,-2⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,2⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-18,1790⟩ (by decide))) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,-2⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-786,-2610⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨-236,-60⟩,⟨223,104⟩,⟨194,-181⟩⟩ ⟨⟨-213,-335⟩,⟨-279,-93⟩,⟨-286,155⟩⟩ ⟨⟨172,-240⟩,⟨267,234⟩,⟨-290,49⟩⟩ ⟨229,-157⟩ ⟨-143,-17⟩ ⟨150,137⟩ (by decide +kernel))
  case hb => exact cpCert ⟨98691837,3863908⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut25 : Reject ⟨29,29⟩ ⟨-82044596,-82044596⟩ (3*(picked vs1 ⟨0,by decide⟩).t) (picked vs1 ⟨0,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨-82044596,82044596⟩ ⟨-82044596,82044596⟩ ⟨-22,43⟩ _ ⟨⟨-478404746,2535581645⟩,⟨-743887137,1726908397⟩,⟨-818256096,-863463526⟩⟩ 207293
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨5,2⟩:G)^5*(⟨5,-2⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨5,2⟩:G)^5*(⟨5,-2⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,2⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-18,1790⟩ (by decide))) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,-2⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-786,-2610⟩ (by decide)))
  case boosted =>
    unfold boost
    refine ⟨cpCert ⟨5,8⟩ (by decide +kernel),.inr ⟨divCert (by decide +kernel),
      cpCert ⟨1373281,-7726234⟩ (by decide +kernel),divCert (by decide +kernel),
      divCert (by decide +kernel),divCert (by decide +kernel)⟩⟩
  case cut => exact (rule _ _ _ ⟨⟨295,-239⟩,⟨-602,-51⟩,⟨-1285,615⟩⟩ ⟨⟨87,427⟩,⟨-1482,545⟩,⟨1259,16⟩⟩ ⟨⟨533,-1879⟩,⟨276,423⟩,⟨508,-433⟩⟩ ⟨-221,413⟩ ⟨796,-114⟩ ⟨-548,345⟩ (by decide +kernel))
  case hb => exact cpCert ⟨27630193,19968920⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut33 : Reject ⟨29,29⟩ ⟨-82044596,-82044596⟩ (3*(picked vs1 ⟨8,by decide⟩).t) (picked vs1 ⟨8,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨-82044596,82044596⟩ ⟨-82044596,82044596⟩ ⟨-37,10⟩ _ ⟨⟨-1146398020,-1209434383⟩,⟨1507426989,-905784479⟩,⟨-367231291,-1139425270⟩⟩ 224446
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨5,2⟩:G)^5*(⟨5,-2⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨5,2⟩:G)^5*(⟨5,-2⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,2⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-18,1790⟩ (by decide))) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,-2⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-786,-2610⟩ (by decide)))
  case boosted =>
    unfold boost
    refine ⟨cpCert ⟨5,-19⟩ (by decide +kernel),.inr ⟨divCert (by decide +kernel),
      cpCert ⟨10108702,-7162344⟩ (by decide +kernel),divCert (by decide +kernel),
      divCert (by decide +kernel),divCert (by decide +kernel)⟩⟩
  case cut => exact (rule _ _ _ ⟨⟨-223,507⟩,⟨-894,-887⟩,⟨514,-20⟩⟩ ⟨⟨-1470,-177⟩,⟨-521,70⟩,⟨-420,617⟩⟩ ⟨⟨1073,300⟩,⟨829,-593⟩,⟨-1356,763⟩⟩ ⟨109,-450⟩ ⟨-368,628⟩ ⟨530,10⟩ (by decide +kernel))
  case hb => exact cpCert ⟨35197209,8191552⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut36 : Reject ⟨29,29⟩ ⟨-82044596,-82044596⟩ (3*(picked vs1 ⟨11,by decide⟩).t) (picked vs1 ⟨11,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨-82044596,82044596⟩ ⟨-82044596,82044596⟩ ⟨4,-9⟩ _ ⟨⟨-166278292,-18289897⟩,⟨117002816,389506103⟩,⟨187735390,59941340⟩⟩ 98995
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨5,2⟩:G)^5*(⟨5,-2⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨5,2⟩:G)^5*(⟨5,-2⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,2⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-18,1790⟩ (by decide))) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,-2⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-786,-2610⟩ (by decide)))
  case boosted =>
    unfold boost
    refine ⟨cpCert ⟨1,4⟩ (by decide +kernel),.inr ⟨divCert (by decide +kernel),
      cpCert ⟨183733,5937⟩ (by decide +kernel),divCert (by decide +kernel),
      divCert (by decide +kernel),divCert (by decide +kernel)⟩⟩
  case cut => exact (rule _ _ _ ⟨⟨-239,-177⟩,⟨345,213⟩,⟨1132,15⟩⟩ ⟨⟨595,-340⟩,⟨801,-340⟩,⟨352,40⟩⟩ ⟨⟨116,530⟩,⟨404,-264⟩,⟨645,622⟩⟩ ⟨280,-85⟩ ⟨341,-42⟩ ⟨227,-123⟩ (by decide +kernel))
  case hb => exact cpCert ⟨-6940491,-12319596⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut44 : Reject ⟨29,29⟩ ⟨-82044596,-82044596⟩ (3*(picked vs1 ⟨19,by decide⟩).t) (picked vs1 ⟨19,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨-82044596,82044596⟩ ⟨-82044596,82044596⟩ ⟨-18,25⟩ _ ⟨⟨752442958,1003998179⟩,⟨-1712058404,146058151⟩,⟨735852429,-732105337⟩⟩ 255425
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨5,2⟩:G)^5*(⟨5,-2⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨5,2⟩:G)^5*(⟨5,-2⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,2⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-18,1790⟩ (by decide))) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,-2⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-786,-2610⟩ (by decide)))
  case boosted =>
    unfold boost
    refine ⟨cpCert ⟨-11,4⟩ (by decide +kernel),.inr ⟨divCert (by decide +kernel),
      cpCert ⟨12646527,-11463404⟩ (by decide +kernel),divCert (by decide +kernel),
      divCert (by decide +kernel),divCert (by decide +kernel)⟩⟩
  case cut => exact (rule _ _ _ ⟨⟨-138,-61⟩,⟨-433,-806⟩,⟨-484,643⟩⟩ ⟨⟨-446,-1436⟩,⟨-253,505⟩,⟨-725,108⟩⟩ ⟨⟨-896,270⟩,⟨13,-1433⟩,⟨503,-824⟩⟩ ⟨-583,169⟩ ⟨457,361⟩ ⟨-172,-309⟩ (by decide +kernel))
  case hb => exact cpCert ⟨54270917,-27900300⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut47 : Reject ⟨29,29⟩ ⟨-82044596,-82044596⟩ (3*(picked vs1 ⟨22,by decide⟩).t) (picked vs1 ⟨22,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨-82044596,82044596⟩ ⟨-82044596,82044596⟩ ⟨-39,-50⟩ _ ⟨⟨-1548097581,886405326⟩,⟨-1147000122,-955894642⟩,⟨-2476305485,-3009945615⟩⟩ 244917
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨5,2⟩:G)^5*(⟨5,-2⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨5,2⟩:G)^5*(⟨5,-2⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,2⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-18,1790⟩ (by decide))) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,-2⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-786,-2610⟩ (by decide)))
  case boosted =>
    unfold boost
    refine ⟨cpCert ⟨9,12⟩ (by decide +kernel),.inr ⟨divCert (by decide +kernel),
      cpCert ⟨7733076,6693420⟩ (by decide +kernel),divCert (by decide +kernel),
      divCert (by decide +kernel),divCert (by decide +kernel)⟩⟩
  case cut => exact (rule _ _ _ ⟨⟨-494,-1142⟩,⟨252,149⟩,⟨-410,974⟩⟩ ⟨⟨538,164⟩,⟨712,1850⟩,⟨315,975⟩⟩ ⟨⟨1559,-269⟩,⟨-275,81⟩,⟨608,1503⟩⟩ ⟨748,-128⟩ ⟨188,-837⟩ ⟨107,-504⟩ (by decide +kernel))
  case hb => exact cpCert ⟨12319597,-14686060⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny0 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨1,0⟩:G) ⟨29,29⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (1 : Cb (⟨1,0⟩:G) ⟨29,29⟩) ⟨29,29⟩ ⟨-82044596,-82044596⟩ := by
  apply noExit φ S _ _ _ vs0 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24] inject0 pre0 loc0
  intro i hi
  simp at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · obtain rfl : i = ⟨0,by decide⟩ := Fin.ext hi
    exact cut0
  · obtain rfl : i = ⟨1,by decide⟩ := Fin.ext hi
    exact cut1
  · obtain rfl : i = ⟨2,by decide⟩ := Fin.ext hi
    exact cut2
  · obtain rfl : i = ⟨3,by decide⟩ := Fin.ext hi
    exact cut3
  · obtain rfl : i = ⟨4,by decide⟩ := Fin.ext hi
    exact cut4
  · obtain rfl : i = ⟨5,by decide⟩ := Fin.ext hi
    exact cut5
  · obtain rfl : i = ⟨6,by decide⟩ := Fin.ext hi
    exact cut6
  · obtain rfl : i = ⟨7,by decide⟩ := Fin.ext hi
    exact cut7
  · obtain rfl : i = ⟨8,by decide⟩ := Fin.ext hi
    exact cut8
  · obtain rfl : i = ⟨9,by decide⟩ := Fin.ext hi
    exact cut9
  · obtain rfl : i = ⟨10,by decide⟩ := Fin.ext hi
    exact cut10
  · obtain rfl : i = ⟨11,by decide⟩ := Fin.ext hi
    exact cut11
  · obtain rfl : i = ⟨12,by decide⟩ := Fin.ext hi
    exact cut12
  · obtain rfl : i = ⟨13,by decide⟩ := Fin.ext hi
    exact cut13
  · obtain rfl : i = ⟨14,by decide⟩ := Fin.ext hi
    exact cut14
  · obtain rfl : i = ⟨15,by decide⟩ := Fin.ext hi
    exact cut15
  · obtain rfl : i = ⟨16,by decide⟩ := Fin.ext hi
    exact cut16
  · obtain rfl : i = ⟨17,by decide⟩ := Fin.ext hi
    exact cut17
  · obtain rfl : i = ⟨18,by decide⟩ := Fin.ext hi
    exact cut18
  · obtain rfl : i = ⟨19,by decide⟩ := Fin.ext hi
    exact cut19
  · obtain rfl : i = ⟨20,by decide⟩ := Fin.ext hi
    exact cut20
  · obtain rfl : i = ⟨21,by decide⟩ := Fin.ext hi
    exact cut21
  · obtain rfl : i = ⟨22,by decide⟩ := Fin.ext hi
    exact cut22
  · obtain rfl : i = ⟨23,by decide⟩ := Fin.ext hi
    exact cut23
  · obtain rfl : i = ⟨24,by decide⟩ := Fin.ext hi
    exact cut24
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny1 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨1,0⟩:G) ⟨29,29⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (obj ⟨1,0⟩ ⟨29,29⟩ ⟨2,1⟩ ⟨-82044596,-82044596⟩) ⟨29,29⟩ ⟨-82044596,-82044596⟩ := by
  apply noExit φ S _ _ _ vs1 [0, 8, 11, 19, 22] inject1 pre1 loc1
  intro i hi
  simp at hi
  rcases hi with hi|hi|hi|hi|hi
  · obtain rfl : i = ⟨0,by decide⟩ := Fin.ext hi
    exact cut25
  · obtain rfl : i = ⟨8,by decide⟩ := Fin.ext hi
    exact cut33
  · obtain rfl : i = ⟨11,by decide⟩ := Fin.ext hi
    exact cut36
  · obtain rfl : i = ⟨19,by decide⟩ := Fin.ext hi
    exact cut44
  · obtain rfl : i = ⟨22,by decide⟩ := Fin.ext hi
    exact cut47
end F21
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma done21 (clh : Squarefree ((⟨1,0⟩:G)*⟨29,29⟩) → Short ⟨1,0⟩ ⟨29,29⟩) : ¬ bad ⟨29,29⟩ := by
  have he : Squarefree (⟨1,0⟩:G) := (by exact IsUnit.squarefree (Zsqrtd.norm_eq_one_iff.mp (by decide)))
  have hf : Squarefree (⟨29,29⟩:G) := (sfTwo ⟨1,-1⟩ ⟨0,29⟩ (by decide) (cp (by decide)) (by decide) (sfTwo ⟨5,2⟩ ⟨2,5⟩ (by decide) (cpCert ⟨-2,2⟩ (by decide)) (by decide) (sfPrime (by decide))))
  have hp : IsCoprime (⟨1,0⟩:G) ⟨29,29⟩ := (cp (by decide))
  have hh := clh (squarefree_mul_iff.mpr ⟨hp.isRelPrime,he,hf⟩)
  obtain ⟨K,_,_,φ,S⟩ := construct (by decide) he hf hp
    (lower hh (mul_ne_zero he.ne_zero hf.ne_zero))
  apply splitCase (e:=⟨1,0⟩) (f:=⟨29,29⟩) _ ⟨1,0⟩ ⟨2,1⟩ (by decide) (by decide)
    (by unfold multiple;decide)
  · exact F21.deny0 φ S
  · right; right; exact F21.deny1 φ S
namespace F22
def vs0 : List (Rep ⟨5,-2⟩ ⟨1,1⟩) := [⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-70,-11⟩,⟨9,-30⟩,⟨8,19⟩⟩,⟨-4,1⟩,⟨⟨-70,-11⟩,⟨9,-30⟩,⟨8,19⟩⟩,⟨1,1⟩⟩,⟨⟨⟨-58,-15⟩,⟨7,10⟩,⟨18,-5⟩⟩,⟨10,-1⟩,⟨⟨-58,-15⟩,⟨7,10⟩,⟨18,-5⟩⟩,⟨3,1⟩⟩,⟨⟨⟨-989,-842⟩,⟨446,-428⟩,⟨-49,380⟩⟩,⟨-4,-25⟩,⟨⟨-989,-842⟩,⟨446,-428⟩,⟨-49,380⟩⟩,⟨3,1⟩⟩,⟨⟨⟨231,-172⟩,⟨-129,-2⟩,⟨10,83⟩⟩,⟨-1,-6⟩,⟨⟨231,-172⟩,⟨-129,-2⟩,⟨10,83⟩⟩,⟨3,-3⟩⟩,⟨⟨⟨-741,128⟩,⟨-379,351⟩,⟨-329,-5⟩⟩,⟨1,10⟩,⟨⟨-741,128⟩,⟨-379,351⟩,⟨-329,-5⟩⟩,⟨-1,1⟩⟩,⟨⟨⟨-15,18⟩,⟨-7,-6⟩,⟨7,0⟩⟩,⟨1,0⟩,⟨⟨-15,18⟩,⟨-7,-6⟩,⟨7,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-10,11⟩,⟨-3,-8⟩,⟨6,1⟩⟩,⟨-4,-1⟩,⟨⟨-10,11⟩,⟨-3,-8⟩,⟨6,1⟩⟩,⟨-1,1⟩⟩,⟨⟨⟨-30,87⟩,⟨1,39⟩,⟨-7,24⟩⟩,⟨-1,0⟩,⟨⟨-30,87⟩,⟨1,39⟩,⟨-7,24⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-74,151⟩,⟨-105,28⟩,⟨-1,-22⟩⟩,⟨10,13⟩,⟨⟨-74,151⟩,⟨-105,28⟩,⟨-1,-22⟩⟩,⟨-5,-5⟩⟩,⟨⟨⟨192,-97⟩,⟨42,93⟩,⟨-59,-34⟩⟩,⟨-4,11⟩,⟨⟨192,-97⟩,⟨42,93⟩,⟨-59,-34⟩⟩,⟨6,2⟩⟩,⟨⟨⟨-140,19⟩,⟨-38,107⟩,⟨-1,39⟩⟩,⟨14,-9⟩,⟨⟨-140,19⟩,⟨-38,107⟩,⟨-1,39⟩⟩,⟨10,5⟩⟩,⟨⟨⟨-195,-564⟩,⟨344,13⟩,⟨-147,71⟩⟩,⟨-25,-6⟩,⟨⟨-195,-564⟩,⟨344,13⟩,⟨-147,71⟩⟩,⟨5,-9⟩⟩,⟨⟨⟨-16,63⟩,⟨31,-10⟩,⟨-16,-20⟩⟩,⟨-4,-5⟩,⟨⟨-16,63⟩,⟨31,-10⟩,⟨-16,-20⟩⟩,⟨-1,0⟩⟩,⟨⟨⟨157,216⟩,⟨-106,58⟩,⟨31,-71⟩⟩,⟨1,0⟩,⟨⟨157,216⟩,⟨-106,58⟩,⟨31,-71⟩⟩,⟨0,0⟩⟩,⟨⟨⟨46,23⟩,⟨-21,-7⟩,⟨-5,5⟩⟩,⟨8,-5⟩,⟨⟨46,23⟩,⟨-21,-7⟩,⟨-5,5⟩⟩,⟨-4,-2⟩⟩,⟨⟨⟨-60,141⟩,⟨60,-34⟩,⟨-27,-35⟩⟩,⟨0,-1⟩,⟨⟨-60,141⟩,⟨60,-34⟩,⟨-27,-35⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-6,41⟩,⟨-26,0⟩,⟨6,-10⟩⟩,⟨-6,-5⟩,⟨⟨-6,41⟩,⟨-26,0⟩,⟨6,-10⟩⟩,⟨1,5⟩⟩,⟨⟨⟨196,117⟩,⟨-77,89⟩,⟨-4,-75⟩⟩,⟨7,-10⟩,⟨⟨196,117⟩,⟨-77,89⟩,⟨-4,-75⟩⟩,⟨2,-4⟩⟩,⟨⟨⟨273,522⟩,⟨-254,94⟩,⟨93,-145⟩⟩,⟨-7,-2⟩,⟨⟨273,522⟩,⟨-254,94⟩,⟨93,-145⟩⟩,⟨3,4⟩⟩,⟨⟨⟨138,-323⟩,⟨-132,81⟩,⟨60,79⟩⟩,⟨10,-3⟩,⟨⟨138,-323⟩,⟨-132,81⟩,⟨60,79⟩⟩,⟨-4,0⟩⟩,⟨⟨⟨67,-42⟩,⟨-19,38⟩,⟨-29,-39⟩⟩,⟨5,-16⟩,⟨⟨67,-42⟩,⟨-19,38⟩,⟨-29,-39⟩⟩,⟨-3,3⟩⟩,⟨⟨⟨17,-26⟩,⟨0,6⟩,⟨-4,3⟩⟩,⟨-6,1⟩,⟨⟨17,-26⟩,⟨0,6⟩,⟨-4,3⟩⟩,⟨-1,3⟩⟩,⟨⟨⟨41,-44⟩,⟨18,-39⟩,⟨21,-9⟩⟩,⟨7,-2⟩,⟨⟨41,-44⟩,⟨18,-39⟩,⟨21,-9⟩⟩,⟨3,-1⟩⟩,⟨⟨⟨118,-99⟩,⟨32,-62⟩,⟨34,-29⟩⟩,⟨1,0⟩,⟨⟨118,-99⟩,⟨32,-62⟩,⟨34,-29⟩⟩,⟨0,0⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre0 : ∀ i, prepared (1 : Cb (⟨5,-2⟩:G) ⟨1,1⟩) ⟨41,1⟩ ⟨604059972,-159774412⟩ (picked vs0 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject0 : ∀ i j, Arrives (picked vs0 i).w (picked vs0 j) → i=j := by
  apply injectTags _ (⟨9,19,32⟩ : Place 41) (⟨91,54,80⟩ : Place 101) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc0 : ∀ i : Fin 25, (test left ⟨41,1⟩ ⟨604059972,-159774412⟩ (picked vs0 i).w && test right ⟨41,1⟩ ⟨604059972,-159774412⟩ (picked vs0 i).w) = true → i.val ∈ [] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny0 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨5,-2⟩:G) ⟨1,1⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (1 : Cb (⟨5,-2⟩:G) ⟨1,1⟩) ⟨41,1⟩ ⟨604059972,-159774412⟩ := by
  apply noExit φ S _ _ _ vs0 [] inject0 pre0 loc0
  intro i hi
  simp at hi
end F22
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma done22 (clh : Squarefree ((⟨5,-2⟩:G)*⟨1,1⟩) → Short ⟨5,-2⟩ ⟨1,1⟩) : ¬ bad ⟨41,1⟩ := by
  have he : Squarefree (⟨5,-2⟩:G) := (sfPrime (by decide))
  have hf : Squarefree (⟨1,1⟩:G) := (sfPrime (by decide))
  have hp : IsCoprime (⟨5,-2⟩:G) ⟨1,1⟩ := (cp (by decide))
  have hh := clh (squarefree_mul_iff.mpr ⟨hp.isRelPrime,he,hf⟩)
  obtain ⟨K,_,_,φ,S⟩ := construct (by decide) he hf hp
    (lower hh (mul_ne_zero he.ne_zero hf.ne_zero))
  apply splitCase (e:=⟨5,-2⟩) (f:=⟨1,1⟩) _ ⟨5,-2⟩ ⟨2,2⟩ (by decide) (by decide)
    (by unfold multiple;decide)
  · exact F22.deny0 φ S
  · right;left;unfold multiple;decide
namespace F23
def vs0 : List (Rep ⟨1,0⟩ ⟨35,25⟩) := [⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-102,-487⟩,⟨5,22⟩,⟨150,-72⟩⟩,⟨16,-21⟩,⟨⟨-102,-487⟩,⟨5,22⟩,⟨150,-72⟩⟩,⟨6,11⟩⟩,⟨⟨⟨36,-99⟩,⟨-8,-4⟩,⟨10,-83⟩⟩,⟨23,-18⟩,⟨⟨36,-99⟩,⟨-8,-4⟩,⟨10,-83⟩⟩,⟨6,2⟩⟩,⟨⟨⟨-9,526⟩,⟨-14,-9⟩,⟨160,-7⟩⟩,⟨-17,-18⟩,⟨⟨-9,526⟩,⟨-14,-9⟩,⟨160,-7⟩⟩,⟨-13,4⟩⟩,⟨⟨⟨-1009,304⟩,⟨54,-132⟩,⟨54,140⟩⟩,⟨-37,68⟩,⟨⟨-1009,304⟩,⟨54,-132⟩,⟨54,140⟩⟩,⟨-37,21⟩⟩,⟨⟨⟨-15,258⟩,⟨101,70⟩,⟨-779,286⟩⟩,⟨95,-82⟩,⟨⟨-15,258⟩,⟨101,70⟩,⟨-779,286⟩⟩,⟨59,-4⟩⟩,⟨⟨⟨-368,795⟩,⟨-122,-55⟩,⟨435,32⟩⟩,⟨-22,-15⟩,⟨⟨-368,795⟩,⟨-122,-55⟩,⟨435,32⟩⟩,⟨6,13⟩⟩,⟨⟨⟨-29967,-33380⟩,⟨2979,-1850⟩,⟨-2296,13047⟩⟩,⟨-23,-130⟩,⟨⟨-29967,-33380⟩,⟨2979,-1850⟩,⟨-2296,13047⟩⟩,⟨-18,19⟩⟩,⟨⟨⟨38065,-48594⟩,⟨3582,3557⟩,⟨-17552,1031⟩⟩,⟨-95,-66⟩,⟨⟨38065,-48594⟩,⟨3582,3557⟩,⟨-17552,1031⟩⟩,⟨6,46⟩⟩,⟨⟨⟨7805,-9698⟩,⟨292,-973⟩,⟨1595,-3147⟩⟩,⟨25,82⟩,⟨⟨7805,-9698⟩,⟨292,-973⟩,⟨1595,-3147⟩⟩,⟨-14,30⟩⟩,⟨⟨⟨5,144⟩,⟨8,-5⟩,⟨-24,-4⟩⟩,⟨-5,-4⟩,⟨⟨5,144⟩,⟨8,-5⟩,⟨-24,-4⟩⟩,⟨1,1⟩⟩,⟨⟨⟨945,5158⟩,⟨70,918⟩,⟨1643,3146⟩⟩,⟨0,43⟩,⟨⟨945,5158⟩,⟨70,918⟩,⟨1643,3146⟩⟩,⟨-7,1⟩⟩,⟨⟨⟨-718,-4275⟩,⟨-366,390⟩,⟨720,104⟩⟩,⟨-22,175⟩,⟨⟨-718,-4275⟩,⟨-366,390⟩,⟨720,104⟩⟩,⟨68,-21⟩⟩,⟨⟨⟨-1389,644⟩,⟨121,-90⟩,⟨-132,-43⟩⟩,⟨-17,38⟩,⟨⟨-1389,644⟩,⟨121,-90⟩,⟨-132,-43⟩⟩,⟨2,2⟩⟩,⟨⟨⟨-570,-2309⟩,⟨-74,179⟩,⟨677,51⟩⟩,⟨0,-1⟩,⟨⟨-570,-2309⟩,⟨-74,179⟩,⟨677,51⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-13,-120⟩,⟨15,0⟩,⟨-18,43⟩⟩,⟨3,10⟩,⟨⟨-13,-120⟩,⟨15,0⟩,⟨-18,43⟩⟩,⟨-1,4⟩⟩,⟨⟨⟨-1589,-3620⟩,⟨-237,-218⟩,⟨-656,-918⟩⟩,⟨1,0⟩,⟨⟨-1589,-3620⟩,⟨-237,-218⟩,⟨-656,-918⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-952,295⟩,⟨73,26⟩,⟨-54,-345⟩⟩,⟨22,-45⟩,⟨⟨-952,295⟩,⟨73,26⟩,⟨-54,-345⟩⟩,⟨-4,15⟩⟩,⟨⟨⟨158,177⟩,⟨17,-12⟩,⟨4,-6⟩⟩,⟨16,-9⟩,⟨⟨158,177⟩,⟨17,-12⟩,⟨4,-6⟩⟩,⟨9,1⟩⟩,⟨⟨⟨1633,-962⟩,⟨23,149⟩,⟨-374,-153⟩⟩,⟨16,-41⟩,⟨⟨1633,-962⟩,⟨23,149⟩,⟨-374,-153⟩⟩,⟨4,-4⟩⟩,⟨⟨⟨1000,-157⟩,⟨78,-40⟩,⟨274,-51⟩⟩,⟨-35,-2⟩,⟨⟨1000,-157⟩,⟨78,-40⟩,⟨274,-51⟩⟩,⟨-4,1⟩⟩,⟨⟨⟨1392,-555⟩,⟨-45,52⟩,⟨-163,95⟩⟩,⟨38,5⟩,⟨⟨1392,-555⟩,⟨-45,52⟩,⟨-163,95⟩⟩,⟨-4,5⟩⟩,⟨⟨⟨1754,-279⟩,⟨-141,-21⟩,⟨13,616⟩⟩,⟨37,-38⟩,⟨⟨1754,-279⟩,⟨-141,-21⟩,⟨13,616⟩⟩,⟨6,19⟩⟩,⟨⟨⟨7295,-7772⟩,⟨328,-775⟩,⟨1762,-2254⟩⟩,⟨125,48⟩,⟨⟨7295,-7772⟩,⟨328,-775⟩,⟨1762,-2254⟩⟩,⟨6,96⟩⟩,⟨⟨⟨313,-1632⟩,⟨125,40⟩,⟨-392,247⟩⟩,⟨1,14⟩,⟨⟨313,-1632⟩,⟨125,40⟩,⟨-392,247⟩⟩,⟨-4,7⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre0 : ∀ i, prepared (1 : Cb (⟨1,0⟩:G) ⟨35,25⟩) ⟨35,25⟩ ⟨-147087500,5937500⟩ (picked vs0 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject0 : ∀ i j, Arrives (picked vs0 i).w (picked vs0 j) → i=j := by
  apply injectTags _ (⟨10,20,90⟩ : Place 101) (⟨91,71,24⟩ : Place 101) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc0 : ∀ i : Fin 25, (test left ⟨35,25⟩ ⟨-147087500,5937500⟩ (picked vs0 i).w && test right ⟨35,25⟩ ⟨-147087500,5937500⟩ (picked vs0 i).w) = true → i.val ∈ [0] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut0 : Reject ⟨35,25⟩ ⟨-147087500,5937500⟩ (3*(picked vs0 ⟨0,by decide⟩).t) (picked vs0 ⟨0,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨5937500,147087500⟩ ⟨1187500,29417500⟩ ⟨1,0⟩ _ ⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩ 5757
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨2,-1⟩:G)^5*(⟨2,1⟩:G)^5*(⟨6,-1⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨2,-1⟩:G)^4*(⟨2,1⟩:G)^4*(⟨6,-1⟩:G)^5) (by decide) (by decide) (losses (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (lost5 (p:=⟨2,-1⟩) (q:=⟨2,1⟩) (fromPrime (by decide)) (by decide) (cpCert ⟨-1,0⟩ (by decide)) (otherFive _ _) 4) (cpCert ⟨2,-4⟩ (by decide))) (lost5 (p:=⟨2,1⟩) (q:=⟨2,-1⟩) (fromPrime (by decide)) (by decide) (cpCert ⟨-1,0⟩ (by decide)) (special5 _ _) 4) (cpCert ⟨-8,-10⟩ (by decide))) (loses (oddOk (p:=37) (n:=7) (j:=702495890784) (m:=(⟨6,-1⟩:G)^5) (by decide) (by decide) (by decide) ⟨6,-1⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨2561,493⟩ (by decide)))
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
lemma deny0 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨1,0⟩:G) ⟨35,25⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (1 : Cb (⟨1,0⟩:G) ⟨35,25⟩) ⟨35,25⟩ ⟨-147087500,5937500⟩ := by
  apply noExit φ S _ _ _ vs0 [0] inject0 pre0 loc0
  intro i hi
  simp at hi
  · obtain rfl : i = ⟨0,by decide⟩ := Fin.ext hi
    exact cut0
end F23
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma done23 (clh : Squarefree ((⟨1,0⟩:G)*⟨35,25⟩) → Short ⟨1,0⟩ ⟨35,25⟩) : ¬ bad ⟨35,25⟩ := by
  have he : Squarefree (⟨1,0⟩:G) := (by exact IsUnit.squarefree (Zsqrtd.norm_eq_one_iff.mp (by decide)))
  have hf : Squarefree (⟨35,25⟩:G) := (sfTwo ⟨1,-1⟩ ⟨5,30⟩ (by decide) (cp (by decide)) (by decide) (sfTwo ⟨2,-1⟩ ⟨-4,13⟩ (by decide) (cpCert ⟨-4,-4⟩ (by decide)) (by decide) (sfTwo ⟨2,1⟩ ⟨1,6⟩ (by decide) (cp (by decide)) (by decide) (sfPrime (by decide)))))
  have hp : IsCoprime (⟨1,0⟩:G) ⟨35,25⟩ := (cp (by decide))
  have hh := clh (squarefree_mul_iff.mpr ⟨hp.isRelPrime,he,hf⟩)
  obtain ⟨K,_,_,φ,S⟩ := construct (by decide) he hf hp
    (lower hh (mul_ne_zero he.ne_zero hf.ne_zero))
  apply splitCase (e:=⟨1,0⟩) (f:=⟨35,25⟩) _ ⟨1,0⟩ ⟨2,2⟩ (by decide) (by decide)
    (by unfold multiple;decide)
  · exact F23.deny0 φ S
  · right;left;unfold multiple;decide
namespace F24
def vs0 : List (Rep ⟨2,1⟩ ⟨7,-5⟩) := [⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨1839,-3400⟩,⟨455,-467⟩,⟨487,-965⟩⟩,⟨9,10⟩,⟨⟨1839,-3400⟩,⟨455,-467⟩,⟨487,-965⟩⟩,⟨-2,3⟩⟩,⟨⟨⟨-141,-152⟩,⟨-20,32⟩,⟨56,-19⟩⟩,⟨0,-1⟩,⟨⟨-141,-152⟩,⟨-20,32⟩,⟨56,-19⟩⟩,⟨0,0⟩⟩,⟨⟨⟨60,11⟩,⟨-9,6⟩,⟨-7,-16⟩⟩,⟨0,-1⟩,⟨⟨60,11⟩,⟨-9,6⟩,⟨-7,-16⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-329,-254⟩,⟨-25,-48⟩,⟨-95,-78⟩⟩,⟨-17,22⟩,⟨⟨-329,-254⟩,⟨-25,-48⟩,⟨-95,-78⟩⟩,⟨2,-6⟩⟩,⟨⟨⟨-6047,2302⟩,⟨651,986⟩,⟨137,-1770⟩⟩,⟨-19,46⟩,⟨⟨-6047,2302⟩,⟨651,986⟩,⟨137,-1770⟩⟩,⟨-18,1⟩⟩,⟨⟨⟨703,-3410⟩,⟨326,525⟩,⟨-868,399⟩⟩,⟨-5,24⟩,⟨⟨703,-3410⟩,⟨326,525⟩,⟨-868,399⟩⟩,⟨6,-8⟩⟩,⟨⟨⟨701,-976⟩,⟨170,-127⟩,⟨206,-277⟩⟩,⟨-27,-22⟩,⟨⟨701,-976⟩,⟨170,-127⟩,⟨206,-277⟩⟩,⟨2,-5⟩⟩,⟨⟨⟨-456,-107⟩,⟨44,-79⟩,⟨111,157⟩⟩,⟨-16,-9⟩,⟨⟨-456,-107⟩,⟨44,-79⟩,⟨111,157⟩⟩,⟨-3,-4⟩⟩,⟨⟨⟨2524,-169⟩,⟨-154,-402⟩,⟨-295,590⟩⟩,⟨-9,-56⟩,⟨⟨2524,-169⟩,⟨-154,-402⟩,⟨-295,590⟩⟩,⟨16,14⟩⟩,⟨⟨⟨73,-72⟩,⟨-4,16⟩,⟨-31,-11⟩⟩,⟨-3,-8⟩,⟨⟨73,-72⟩,⟨-4,16⟩,⟨-31,-11⟩⟩,⟨4,-2⟩⟩,⟨⟨⟨221,-28⟩,⟨-16,-36⟩,⟨-16,62⟩⟩,⟨5,-4⟩,⟨⟨221,-28⟩,⟨-16,-36⟩,⟨-16,62⟩⟩,⟨-4,-1⟩⟩,⟨⟨⟨-74,-183⟩,⟨32,17⟩,⟨-25,46⟩⟩,⟨10,-9⟩,⟨⟨-74,-183⟩,⟨32,17⟩,⟨-25,46⟩⟩,⟨-1,-5⟩⟩,⟨⟨⟨0,-1⟩,⟨-4,-2⟩,⟨7,1⟩⟩,⟨0,1⟩,⟨⟨0,-1⟩,⟨-4,-2⟩,⟨7,1⟩⟩,⟨0,0⟩⟩,⟨⟨⟨53,18⟩,⟨-10,-1⟩,⟨0,-23⟩⟩,⟨5,-4⟩,⟨⟨53,18⟩,⟨-10,-1⟩,⟨0,-23⟩⟩,⟨1,0⟩⟩,⟨⟨⟨-596,-311⟩,⟨-32,95⟩,⟨38,-1⟩⟩,⟨-28,43⟩,⟨⟨-596,-311⟩,⟨-32,95⟩,⟨38,-1⟩⟩,⟨-15,4⟩⟩,⟨⟨⟨449,2850⟩,⟨496,-215⟩,⟨-791,-241⟩⟩,⟨-1,0⟩,⟨⟨449,2850⟩,⟨496,-215⟩,⟨-791,-241⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-264,547⟩,⟨-72,84⟩,⟨-59,163⟩⟩,⟨0,1⟩,⟨⟨-264,547⟩,⟨-72,84⟩,⟨-59,163⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-87,-1452⟩,⟨74,-254⟩,⟨-53,-442⟩⟩,⟨2,17⟩,⟨⟨-87,-1452⟩,⟨74,-254⟩,⟨-53,-442⟩⟩,⟨1,2⟩⟩,⟨⟨⟨-27,-172⟩,⟨3,-33⟩,⟨-15,-48⟩⟩,⟨0,1⟩,⟨⟨-27,-172⟩,⟨3,-33⟩,⟨-15,-48⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-130,17⟩,⟨-5,-27⟩,⟨10,-2⟩⟩,⟨6,-5⟩,⟨⟨-130,17⟩,⟨-5,-27⟩,⟨10,-2⟩⟩,⟨-1,0⟩⟩,⟨⟨⟨137,-260⟩,⟨16,58⟩,⟨-90,20⟩⟩,⟨-3,-8⟩,⟨⟨137,-260⟩,⟨16,58⟩,⟨-90,20⟩⟩,⟨-3,-2⟩⟩,⟨⟨⟨-4,5⟩,⟨-2,1⟩,⟨-8,7⟩⟩,⟨-8,3⟩,⟨⟨-4,5⟩,⟨-2,1⟩,⟨-8,7⟩⟩,⟨-3,-1⟩⟩,⟨⟨⟨157,-22⟩,⟨-10,-26⟩,⟨-10,41⟩⟩,⟨-8,3⟩,⟨⟨157,-22⟩,⟨-10,-26⟩,⟨-10,41⟩⟩,⟨-2,-2⟩⟩,⟨⟨⟨-103,-698⟩,⟨-92,37⟩,⟨168,74⟩⟩,⟨15,-26⟩,⟨⟨-103,-698⟩,⟨-92,37⟩,⟨168,74⟩⟩,⟨13,5⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre0 : ∀ i, prepared (1 : Cb (⟨2,1⟩:G) ⟨7,-5⟩) ⟨41,13⟩ ⟨-136644756,299463092⟩ (picked vs0 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject0 : ∀ i j, Arrives (picked vs0 i).w (picked vs0 j) → i=j := by
  apply injectTags _ (⟨9,28,29⟩ : Place 41) (⟨11,1,47⟩ : Place 61) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc0 : ∀ i : Fin 25, (test left ⟨41,13⟩ ⟨-136644756,299463092⟩ (picked vs0 i).w && test right ⟨41,13⟩ ⟨-136644756,299463092⟩ (picked vs0 i).w) = true → i.val ∈ [0, 17] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut0 : Reject ⟨41,13⟩ ⟨-136644756,299463092⟩ (3*(picked vs0 ⟨0,by decide⟩).t) (picked vs0 ⟨0,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨-136644756,299463092⟩ ⟨5234716,147114188⟩ ⟨1,0⟩ _ ⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩ 5757
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨2,1⟩:G)^11*(⟨6,1⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨2,1⟩:G)^10*(⟨6,1⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (lost5 (p:=⟨2,1⟩) (q:=⟨2,-1⟩) (fromPrime (by decide)) (by decide) (cpCert ⟨-1,0⟩ (by decide)) (special5 _ _) 10) (cpCert ⟨-360,419⟩ (by decide))) (loses (oddOk (p:=37) (n:=7) (j:=702495890784) (m:=(⟨6,1⟩:G)^5) (by decide) (by decide) (by decide) ⟨6,1⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨1009,-6455⟩ (by decide)))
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
lemma cut17 : Reject ⟨41,13⟩ ⟨-136644756,299463092⟩ (3*(picked vs0 ⟨17,by decide⟩).t) (picked vs0 ⟨17,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨-136644756,299463092⟩ ⟨5234716,147114188⟩ ⟨1,0⟩ _ ⟨⟨31717452,34503293⟩,⟨-60567668,74150438⟩,⟨-90479271,-60509105⟩⟩ 14468
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨2,1⟩:G)^11*(⟨6,1⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨2,1⟩:G)^10*(⟨6,1⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (lost5 (p:=⟨2,1⟩) (q:=⟨2,-1⟩) (fromPrime (by decide)) (by decide) (cpCert ⟨-1,0⟩ (by decide)) (special5 _ _) 10) (cpCert ⟨-360,419⟩ (by decide))) (loses (oddOk (p:=37) (n:=7) (j:=702495890784) (m:=(⟨6,1⟩:G)^5) (by decide) (by decide) (by decide) ⟨6,1⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨1009,-6455⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨373,317⟩,⟨-89,91⟩,⟨-169,-36⟩⟩ ⟨⟨-115,129⟩,⟨-276,255⟩,⟨294,89⟩⟩ ⟨⟨-191,21⟩,⟨-257,456⟩,⟨-274,-21⟩⟩ ⟨168,-80⟩ ⟨-426,199⟩ ⟨-232,2⟩ (by decide +kernel))
  case hb => exact cpCert ⟨88477197,140479772⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny0 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨2,1⟩:G) ⟨7,-5⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (1 : Cb (⟨2,1⟩:G) ⟨7,-5⟩) ⟨41,13⟩ ⟨-136644756,299463092⟩ := by
  apply noExit φ S _ _ _ vs0 [0, 17] inject0 pre0 loc0
  intro i hi
  simp at hi
  rcases hi with hi|hi
  · obtain rfl : i = ⟨0,by decide⟩ := Fin.ext hi
    exact cut0
  · obtain rfl : i = ⟨17,by decide⟩ := Fin.ext hi
    exact cut17
end F24
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma done24 (clh : Squarefree ((⟨2,1⟩:G)*⟨7,-5⟩) → Short ⟨2,1⟩ ⟨7,-5⟩) : ¬ bad ⟨41,13⟩ := by
  have he : Squarefree (⟨2,1⟩:G) := (sfPrime (by decide))
  have hf : Squarefree (⟨7,-5⟩:G) := (sfTwo ⟨1,-1⟩ ⟨6,1⟩ (by decide) (cp (by decide)) (by decide) (sfPrime (by decide)))
  have hp : IsCoprime (⟨2,1⟩:G) ⟨7,-5⟩ := (cp (by decide))
  have hh := clh (squarefree_mul_iff.mpr ⟨hp.isRelPrime,he,hf⟩)
  obtain ⟨K,_,_,φ,S⟩ := construct (by decide) he hf hp
    (lower hh (mul_ne_zero he.ne_zero hf.ne_zero))
  apply splitCase (e:=⟨2,1⟩) (f:=⟨7,-5⟩) _ ⟨2,1⟩ ⟨2,2⟩ (by decide) (by decide)
    (by unfold multiple;decide)
  · exact F24.deny0 φ S
  · right;left;unfold multiple;decide
namespace F25
def vs0 : List (Rep ⟨2,-1⟩ ⟨5,7⟩) := [⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨378,-93⟩,⟨-29,-54⟩,⟨-8,35⟩⟩,⟨-4,-19⟩,⟨⟨378,-93⟩,⟨-29,-54⟩,⟨-8,35⟩⟩,⟨-10,4⟩⟩,⟨⟨⟨-182,-51⟩,⟨8,-35⟩,⟨16,55⟩⟩,⟨10,3⟩,⟨⟨-182,-51⟩,⟨8,-35⟩,⟨16,55⟩⟩,⟨1,2⟩⟩,⟨⟨⟨242,325⟩,⟨65,32⟩,⟨70,90⟩⟩,⟨0,-1⟩,⟨⟨242,325⟩,⟨65,32⟩,⟨70,90⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-2376,117⟩,⟨364,202⟩,⟨319,-600⟩⟩,⟨-37,-8⟩,⟨⟨-2376,117⟩,⟨364,202⟩,⟨319,-600⟩⟩,⟨-2,14⟩⟩,⟨⟨⟨-1,20⟩,⟨2,-3⟩,⟨-5,-3⟩⟩,⟨-1,0⟩,⟨⟨-1,20⟩,⟨2,-3⟩,⟨-5,-3⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-194,-919⟩,⟨298,-117⟩,⟨-234,281⟩⟩,⟨74,-1⟩,⟨⟨-194,-919⟩,⟨298,-117⟩,⟨-234,281⟩⟩,⟨-10,-7⟩⟩,⟨⟨⟨-290,-49⟩,⟨10,-53⟩,⟨32,79⟩⟩,⟨-8,3⟩,⟨⟨-290,-49⟩,⟨10,-53⟩,⟨32,79⟩⟩,⟨3,3⟩⟩,⟨⟨⟨-401,200⟩,⟨-48,66⟩,⟨-114,58⟩⟩,⟨-1,0⟩,⟨⟨-401,200⟩,⟨-48,66⟩,⟨-114,58⟩⟩,⟨0,0⟩⟩,⟨⟨⟨4036,4401⟩,⟨649,633⟩,⟨718,691⟩⟩,⟨-67,22⟩,⟨⟨4036,4401⟩,⟨649,633⟩,⟨718,691⟩⟩,⟨-13,3⟩⟩,⟨⟨⟨-76,1207⟩,⟨130,-178⟩,⟨-289,-189⟩⟩,⟨0,1⟩,⟨⟨-76,1207⟩,⟨130,-178⟩,⟨-289,-189⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-588,265⟩,⟨-47,-122⟩,⟨146,127⟩⟩,⟨0,-11⟩,⟨⟨-588,265⟩,⟨-47,-122⟩,⟨146,127⟩⟩,⟨-3,0⟩⟩,⟨⟨⟨-161,-126⟩,⟨14,34⟩,⟨52,-23⟩⟩,⟨-8,3⟩,⟨⟨-161,-126⟩,⟨14,34⟩,⟨52,-23⟩⟩,⟨-2,2⟩⟩,⟨⟨⟨140,481⟩,⟨63,66⟩,⟨41,137⟩⟩,⟨0,-1⟩,⟨⟨140,481⟩,⟨63,66⟩,⟨41,137⟩⟩,⟨0,0⟩⟩,⟨⟨⟨170,29⟩,⟨-9,33⟩,⟨-20,-41⟩⟩,⟨-1,14⟩,⟨⟨170,29⟩,⟨-9,33⟩,⟨-20,-41⟩⟩,⟨0,1⟩⟩,⟨⟨⟨620,-1379⟩,⟨246,124⟩,⟨-429,47⟩⟩,⟨0,-1⟩,⟨⟨620,-1379⟩,⟨246,124⟩,⟨-429,47⟩⟩,⟨0,0⟩⟩,⟨⟨⟨1189,130⟩,⟨13,48⟩,⟨159,-126⟩⟩,⟨25,62⟩,⟨⟨1189,130⟩,⟨13,48⟩,⟨159,-126⟩⟩,⟨-28,-6⟩⟩,⟨⟨⟨75,82⟩,⟨-16,13⟩,⟨10,-30⟩⟩,⟨-1,0⟩,⟨⟨75,82⟩,⟨-16,13⟩,⟨10,-30⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-553,56⟩,⟨-86,56⟩,⟨-159,19⟩⟩,⟨-1,0⟩,⟨⟨-553,56⟩,⟨-86,56⟩,⟨-159,19⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-480,367⟩,⟨112,-5⟩,⟨-18,-169⟩⟩,⟨-14,-1⟩,⟨⟨-480,367⟩,⟨112,-5⟩,⟨-18,-169⟩⟩,⟨-6,3⟩⟩,⟨⟨⟨5,-22⟩,⟨4,1⟩,⟨-6,2⟩⟩,⟨1,0⟩,⟨⟨5,-22⟩,⟨4,1⟩,⟨-6,2⟩⟩,⟨0,0⟩⟩,⟨⟨⟨80,-83⟩,⟨56,2⟩,⟨-6,53⟩⟩,⟨-19,4⟩,⟨⟨80,-83⟩,⟨56,2⟩,⟨-6,53⟩⟩,⟨2,-4⟩⟩,⟨⟨⟨-40,81⟩,⟨14,-8⟩,⟨-14,-22⟩⟩,⟨0,-1⟩,⟨⟨-40,81⟩,⟨14,-8⟩,⟨-14,-22⟩⟩,⟨0,0⟩⟩,⟨⟨⟨282,201⟩,⟨62,0⟩,⟨85,52⟩⟩,⟨11,14⟩,⟨⟨282,201⟩,⟨62,0⟩,⟨85,52⟩⟩,⟨-7,2⟩⟩,⟨⟨⟨298,-31⟩,⟨49,-31⟩,⟨89,-12⟩⟩,⟨11,0⟩,⟨⟨298,-31⟩,⟨49,-31⟩,⟨89,-12⟩⟩,⟨5,-3⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre0 : ∀ i, prepared (1 : Cb (⟨2,-1⟩:G) ⟨5,7⟩) ⟨43,1⟩ ⟨309502692,-112062556⟩ (picked vs0 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject0 : ∀ i j, Arrives (picked vs0 i).w (picked vs0 j) → i=j := by
  apply injectTags _ (⟨9,30,6⟩ : Place 41) (⟨10,59,72⟩ : Place 101) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc0 : ∀ i : Fin 25, (test left ⟨43,1⟩ ⟨309502692,-112062556⟩ (picked vs0 i).w && test right ⟨43,1⟩ ⟨309502692,-112062556⟩ (picked vs0 i).w) = true → i.val ∈ [0] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut0 : Reject ⟨43,1⟩ ⟨309502692,-112062556⟩ (3*(picked vs0 ⟨0,by decide⟩).t) (picked vs0 ⟨0,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨-112062556,-309502692⟩ ⟨17075516,-146213588⟩ ⟨1,0⟩ _ ⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩ 5757
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨2,-1⟩:G)^11*(⟨6,1⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨2,-1⟩:G)^10*(⟨6,1⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (lost5 (p:=⟨2,-1⟩) (q:=⟨2,1⟩) (fromPrime (by decide)) (by decide) (cpCert ⟨-1,0⟩ (by decide)) (otherFive _ _) 10) (cpCert ⟨419,-360⟩ (by decide))) (loses (oddOk (p:=37) (n:=7) (j:=702495890784) (m:=(⟨6,1⟩:G)^5) (by decide) (by decide) (by decide) ⟨6,1⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨1562,-6838⟩ (by decide)))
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
lemma deny0 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨2,-1⟩:G) ⟨5,7⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (1 : Cb (⟨2,-1⟩:G) ⟨5,7⟩) ⟨43,1⟩ ⟨309502692,-112062556⟩ := by
  apply noExit φ S _ _ _ vs0 [0] inject0 pre0 loc0
  intro i hi
  simp at hi
  · obtain rfl : i = ⟨0,by decide⟩ := Fin.ext hi
    exact cut0
end F25
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma done25 (clh : Squarefree ((⟨2,-1⟩:G)*⟨5,7⟩) → Short ⟨2,-1⟩ ⟨5,7⟩) : ¬ bad ⟨43,1⟩ := by
  have he : Squarefree (⟨2,-1⟩:G) := (sfPrime (by decide))
  have hf : Squarefree (⟨5,7⟩:G) := (sfTwo ⟨1,-1⟩ ⟨-1,6⟩ (by decide) (cp (by decide)) (by decide) (sfPrime (by decide)))
  have hp : IsCoprime (⟨2,-1⟩:G) ⟨5,7⟩ := (cp (by decide))
  have hh := clh (squarefree_mul_iff.mpr ⟨hp.isRelPrime,he,hf⟩)
  obtain ⟨K,_,_,φ,S⟩ := construct (by decide) he hf hp
    (lower hh (mul_ne_zero he.ne_zero hf.ne_zero))
  apply splitCase (e:=⟨2,-1⟩) (f:=⟨5,7⟩) _ ⟨2,-1⟩ ⟨1,2⟩ (by decide) (by decide)
    (by unfold multiple;decide)
  · exact F25.deny0 φ S
  · right;left;unfold multiple;decide
namespace F26
def vs0 : List (Rep ⟨1,0⟩ ⟨37,23⟩) := [⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨3022,2203⟩,⟨-70,-320⟩,⟨-925,695⟩⟩,⟨14,9⟩,⟨⟨3022,2203⟩,⟨-70,-320⟩,⟨-925,695⟩⟩,⟨3,-1⟩⟩,⟨⟨⟨149,342⟩,⟨6,-13⟩,⟨-26,45⟩⟩,⟨-17,28⟩,⟨⟨149,342⟩,⟨6,-13⟩,⟨-26,45⟩⟩,⟨-1,4⟩⟩,⟨⟨⟨-272,-223⟩,⟨-28,20⟩,⟨-188,-19⟩⟩,⟨-25,-6⟩,⟨⟨-272,-223⟩,⟨-28,20⟩,⟨-188,-19⟩⟩,⟨-5,3⟩⟩,⟨⟨⟨-1297,730⟩,⟨-68,-8⟩,⟨95,165⟩⟩,⟨55,38⟩,⟨⟨-1297,730⟩,⟨-68,-8⟩,⟨95,165⟩⟩,⟨28,10⟩⟩,⟨⟨⟨-1352,-405⟩,⟨49,-103⟩,⟨163,367⟩⟩,⟨-6,-1⟩,⟨⟨-1352,-405⟩,⟨49,-103⟩,⟨163,367⟩⟩,⟨-2,-1⟩⟩,⟨⟨⟨-647,1308⟩,⟨-19,114⟩,⟨-153,412⟩⟩,⟨21,-26⟩,⟨⟨-647,1308⟩,⟨-19,114⟩,⟨-153,412⟩⟩,⟨13,-8⟩⟩,⟨⟨⟨-1331,1276⟩,⟨-55,46⟩,⟨-316,9⟩⟩,⟨-73,52⟩,⟨⟨-1331,1276⟩,⟨-55,46⟩,⟨-316,9⟩⟩,⟨29,15⟩⟩,⟨⟨⟨1197,2082⟩,⟨-181,78⟩,⟨189,-634⟩⟩,⟨1,-36⟩,⟨⟨1197,2082⟩,⟨-181,78⟩,⟨189,-634⟩⟩,⟨-16,6⟩⟩,⟨⟨⟨-1135,-1058⟩,⟨-87,67⟩,⟨146,-190⟩⟩,⟨-27,82⟩,⟨⟨-1135,-1058⟩,⟨-87,67⟩,⟨146,-190⟩⟩,⟨-39,9⟩⟩,⟨⟨⟨771,602⟩,⟨70,26⟩,⟨230,112⟩⟩,⟨-9,14⟩,⟨⟨771,602⟩,⟨70,26⟩,⟨230,112⟩⟩,⟨14,-5⟩⟩,⟨⟨⟨-812,-527⟩,⟨-29,-71⟩,⟨164,-109⟩⟩,⟨-47,58⟩,⟨⟨-812,-527⟩,⟨-29,-71⟩,⟨164,-109⟩⟩,⟨-17,-10⟩⟩,⟨⟨⟨6456,-1637⟩,⟨-392,-250⟩,⟨-18,1564⟩⟩,⟨-4,25⟩,⟨⟨6456,-1637⟩,⟨-392,-250⟩,⟨-18,1564⟩⟩,⟨-11,-7⟩⟩,⟨⟨⟨-3319,-5590⟩,⟨-408,-338⟩,⟨-1268,-1424⟩⟩,⟨-3,-58⟩,⟨⟨-3319,-5590⟩,⟨-408,-338⟩,⟨-1268,-1424⟩⟩,⟨-13,-9⟩⟩,⟨⟨⟨7237,11906⟩,⟨818,1100⟩,⟨1184,3182⟩⟩,⟨93,-22⟩,⟨⟨7237,11906⟩,⟨818,1100⟩,⟨1184,3182⟩⟩,⟨23,7⟩⟩,⟨⟨⟨989,462⟩,⟨-39,-79⟩,⟨-217,222⟩⟩,⟨0,1⟩,⟨⟨989,462⟩,⟨-39,-79⟩,⟨-217,222⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-1128,-495⟩,⟨46,88⟩,⟨239,-255⟩⟩,⟨0,-1⟩,⟨⟨-1128,-495⟩,⟨46,88⟩,⟨239,-255⟩⟩,⟨0,0⟩⟩,⟨⟨⟨85,-1848⟩,⟨-97,113⟩,⟨498,187⟩⟩,⟨10,23⟩,⟨⟨85,-1848⟩,⟨-97,113⟩,⟨498,187⟩⟩,⟨-12,0⟩⟩,⟨⟨⟨-2300,-465⟩,⟨134,153⟩,⟨300,-608⟩⟩,⟨30,1⟩,⟨⟨-2300,-465⟩,⟨134,153⟩,⟨300,-608⟩⟩,⟨16,-5⟩⟩,⟨⟨⟨-2824,655⟩,⟨262,626⟩,⟨1604,233⟩⟩,⟨-85,-44⟩,⟨⟨-2824,655⟩,⟨262,626⟩,⟨1604,233⟩⟩,⟨1,-42⟩⟩,⟨⟨⟨261,-1238⟩,⟨-79,65⟩,⟨308,187⟩⟩,⟨6,1⟩,⟨⟨261,-1238⟩,⟨-79,65⟩,⟨308,187⟩⟩,⟨-3,0⟩⟩,⟨⟨⟨854,1233⟩,⟨-94,-140⟩,⟨-413,192⟩⟩,⟨35,86⟩,⟨⟨854,1233⟩,⟨-94,-140⟩,⟨-413,192⟩⟩,⟨6,13⟩⟩,⟨⟨⟨-779,-704⟩,⟨28,-47⟩,⟨-73,182⟩⟩,⟨25,4⟩,⟨⟨-779,-704⟩,⟨28,-47⟩,⟨-73,182⟩⟩,⟨12,-4⟩⟩,⟨⟨⟨684,-141⟩,⟨40,-24⟩,⟨172,-60⟩⟩,⟨-20,21⟩,⟨⟨684,-141⟩,⟨40,-24⟩,⟨172,-60⟩⟩,⟨9,2⟩⟩,⟨⟨⟨-23,246⟩,⟨-15,6⟩,⟨123,-15⟩⟩,⟨-35,18⟩,⟨⟨-23,246⟩,⟨-15,6⟩,⟨123,-15⟩⟩,⟨5,11⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre0 : ∀ i, prepared (1 : Cb (⟨1,0⟩:G) ⟨37,23⟩) ⟨37,23⟩ ⟨-146839828,55398628⟩ (picked vs0 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject0 : ∀ i j, Arrives (picked vs0 i).w (picked vs0 j) → i=j := by
  apply injectTags _ (⟨9,25,36⟩ : Place 41) (⟨50,36,55⟩ : Place 61) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc0 : ∀ i : Fin 25, (test left ⟨37,23⟩ ⟨-146839828,55398628⟩ (picked vs0 i).w && test right ⟨37,23⟩ ⟨-146839828,55398628⟩ (picked vs0 i).w) = true → i.val ∈ [0, 15] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut0 : Reject ⟨37,23⟩ ⟨-146839828,55398628⟩ (3*(picked vs0 ⟨0,by decide⟩).t) (picked vs0 ⟨0,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨55398628,146839828⟩ ⟨55398628,146839828⟩ ⟨1,0⟩ _ ⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩ 5757
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨3,-2⟩:G)^5*(⟨8,3⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨3,-2⟩:G)^5*(⟨8,3⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=13) (n:=7) (j:=163146144) (m:=(⟨3,-2⟩:G)^5) (by decide) (by decide) (by decide) ⟨3,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨239,-29⟩ (by decide))) (loses (oddOk (p:=73) (n:=7) (j:=161292018378816) (m:=(⟨8,3⟩:G)^5) (by decide) (by decide) (by decide) ⟨8,3⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨21282,3045⟩ (by decide)))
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
lemma cut15 : Reject ⟨37,23⟩ ⟨-146839828,55398628⟩ (3*(picked vs0 ⟨15,by decide⟩).t) (picked vs0 ⟨15,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨55398628,146839828⟩ ⟨55398628,146839828⟩ ⟨1,0⟩ _ ⟨⟨-33084890,-27944367⟩,⟨-1880948,-78414733⟩,⟨-28975883,92925700⟩⟩ 33830
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨3,-2⟩:G)^5*(⟨8,3⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨3,-2⟩:G)^5*(⟨8,3⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=13) (n:=7) (j:=163146144) (m:=(⟨3,-2⟩:G)^5) (by decide) (by decide) (by decide) ⟨3,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨239,-29⟩ (by decide))) (loses (oddOk (p:=73) (n:=7) (j:=161292018378816) (m:=(⟨8,3⟩:G)^5) (by decide) (by decide) (by decide) ⟨8,3⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨21282,3045⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨210,-96⟩,⟨-46,-31⟩,⟨115,-136⟩⟩ ⟨⟨114,93⟩,⟨-34,-191⟩,⟨-400,-186⟩⟩ ⟨⟨214,-357⟩,⟨842,-262⟩,⟨-55,566⟩⟩ ⟨87,51⟩ ⟨-180,-155⟩ ⟨-687,355⟩ (by decide +kernel))
  case hb => exact cpCert ⟨-87269571,-9010644⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny0 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨1,0⟩:G) ⟨37,23⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (1 : Cb (⟨1,0⟩:G) ⟨37,23⟩) ⟨37,23⟩ ⟨-146839828,55398628⟩ := by
  apply noExit φ S _ _ _ vs0 [0, 15] inject0 pre0 loc0
  intro i hi
  simp at hi
  rcases hi with hi|hi
  · obtain rfl : i = ⟨0,by decide⟩ := Fin.ext hi
    exact cut0
  · obtain rfl : i = ⟨15,by decide⟩ := Fin.ext hi
    exact cut15
end F26
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma done26 (clh : Squarefree ((⟨1,0⟩:G)*⟨37,23⟩) → Short ⟨1,0⟩ ⟨37,23⟩) : ¬ bad ⟨37,23⟩ := by
  have he : Squarefree (⟨1,0⟩:G) := (by exact IsUnit.squarefree (Zsqrtd.norm_eq_one_iff.mp (by decide)))
  have hf : Squarefree (⟨37,23⟩:G) := (sfTwo ⟨1,-1⟩ ⟨7,30⟩ (by decide) (cp (by decide)) (by decide) (sfTwo ⟨3,-2⟩ ⟨-3,8⟩ (by decide) (cp (by decide)) (by decide) (sfPrime (by decide))))
  have hp : IsCoprime (⟨1,0⟩:G) ⟨37,23⟩ := (cp (by decide))
  have hh := clh (squarefree_mul_iff.mpr ⟨hp.isRelPrime,he,hf⟩)
  obtain ⟨K,_,_,φ,S⟩ := construct (by decide) he hf hp
    (lower hh (mul_ne_zero he.ne_zero hf.ne_zero))
  apply splitCase (e:=⟨1,0⟩) (f:=⟨37,23⟩) _ ⟨1,0⟩ ⟨1,1⟩ (by decide) (by decide)
    (by unfold multiple;decide)
  · exact F26.deny0 φ S
  · right;left;unfold multiple;decide
end ST.Cb
