import Conjectures.GaussianBeal.NineteenTwice.Common

namespace NT
open NumberField
open NumberField.Units
namespace Cb

namespace F21
def vs0 : List (Rep ⟨29,29⟩ ⟨1,0⟩) := [⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-257,-522⟩,⟨163,-40⟩,⟨-2,51⟩⟩,⟨13,0⟩,⟨⟨-257,-522⟩,⟨163,-40⟩,⟨-2,51⟩⟩,⟨-5,-8⟩⟩,⟨⟨⟨-3472,-757⟩,⟨377,-1093⟩,⟨272,238⟩⟩,⟨60,41⟩,⟨⟨-3472,-757⟩,⟨377,-1093⟩,⟨272,238⟩⟩,⟨8,15⟩⟩,⟨⟨⟨9465,5270⟩,⟨-2551,2293⟩,⟨-550,-849⟩⟩,⟨-27,-38⟩,⟨⟨9465,5270⟩,⟨-2551,2293⟩,⟨-550,-849⟩⟩,⟨8,-38⟩⟩,⟨⟨⟨-3219,1530⟩,⟨-736,672⟩,⟨-165,234⟩⟩,⟨29,20⟩,⟨⟨-3219,1530⟩,⟨-736,672⟩,⟨-165,234⟩⟩,⟨-1,-3⟩⟩,⟨⟨⟨354,-3125⟩,⟨918,328⟩,⟨-142,226⟩⟩,⟨-22,17⟩,⟨⟨354,-3125⟩,⟨918,328⟩,⟨-142,226⟩⟩,⟨-14,-6⟩⟩,⟨⟨⟨1685,1888⟩,⟨605,387⟩,⟨195,67⟩⟩,⟨-1,30⟩,⟨⟨1685,1888⟩,⟨605,387⟩,⟨195,67⟩⟩,⟨6,14⟩⟩,⟨⟨⟨-522,-257⟩,⟨-163,-40⟩,⟨-51,2⟩⟩,⟨0,-13⟩,⟨⟨-522,-257⟩,⟨-163,-40⟩,⟨-51,2⟩⟩,⟨5,-8⟩⟩,⟨⟨⟨196,-2567⟩,⟨385,-478⟩,⟨1,-278⟩⟩,⟨-90,53⟩,⟨⟨196,-2567⟩,⟨385,-478⟩,⟨1,-278⟩⟩,⟨-23,3⟩⟩,⟨⟨⟨528,-221⟩,⟨-94,-93⟩,⟨1,38⟩⟩,⟨28,25⟩,⟨⟨528,-221⟩,⟨-94,-93⟩,⟨1,38⟩⟩,⟨3,22⟩⟩,⟨⟨⟨528,221⟩,⟨-93,-94⟩,⟨-1,38⟩⟩,⟨28,-25⟩,⟨⟨528,221⟩,⟨-93,-94⟩,⟨-1,38⟩⟩,⟨-25,3⟩⟩,⟨⟨⟨5763,0⟩,⟨852,852⟩,⟨0,-133⟩⟩,⟨73,0⟩,⟨⟨5763,0⟩,⟨852,852⟩,⟨0,-133⟩⟩,⟨-3,0⟩⟩,⟨⟨⟨386,-361⟩,⟨73,133⟩,⟨-43,10⟩⟩,⟨-8,-5⟩,⟨⟨386,-361⟩,⟨73,133⟩,⟨-43,10⟩⟩,⟨-1,4⟩⟩,⟨⟨⟨2314,953⟩,⟨-435,-420⟩,⟨-37,84⟩⟩,⟨38,-77⟩,⟨⟨2314,953⟩,⟨-435,-420⟩,⟨-37,84⟩⟩,⟨33,-18⟩⟩,⟨⟨⟨-757,-3472⟩,⟨-377,-1093⟩,⟨-238,-272⟩⟩,⟨-41,-60⟩,⟨⟨-757,-3472⟩,⟨-377,-1093⟩,⟨-238,-272⟩⟩,⟨-8,15⟩⟩,⟨⟨⟨-16263,4734⟩,⟨-265,-4656⟩,⟨1318,336⟩⟩,⟨94,75⟩,⟨⟨-16263,4734⟩,⟨-265,-4656⟩,⟨1318,336⟩⟩,⟨-9,-57⟩⟩,⟨⟨⟨-5270,-9465⟩,⟨-2551,-2293⟩,⟨-849,-550⟩⟩,⟨-38,-27⟩,⟨⟨-5270,-9465⟩,⟨-2551,-2293⟩,⟨-849,-550⟩⟩,⟨3,27⟩⟩,⟨⟨⟨-2313,-5984⟩,⟨-1013,-1491⟩,⟨-409,-317⟩⟩,⟨-55,-2⟩,⟨⟨-2313,-5984⟩,⟨-1013,-1491⟩,⟨-409,-317⟩⟩,⟨9,-3⟩⟩,⟨⟨⟨361,-386⟩,⟨73,-133⟩,⟨10,-43⟩⟩,⟨-5,-8⟩,⟨⟨361,-386⟩,⟨73,-133⟩,⟨10,-43⟩⟩,⟨1,4⟩⟩,⟨⟨⟨-443,-112⟩,⟨51,-120⟩,⟨31,27⟩⟩,⟨4,-15⟩,⟨⟨-443,-112⟩,⟨51,-120⟩,⟨31,27⟩⟩,⟨13,-4⟩⟩,⟨⟨⟨-2314,953⟩,⟨420,435⟩,⟨-37,-84⟩⟩,⟨-38,-77⟩,⟨⟨-2314,953⟩,⟨420,435⟩,⟨-37,-84⟩⟩,⟨33,18⟩⟩,⟨⟨⟨16263,4734⟩,⟨4656,265⟩,⟨1318,-336⟩⟩,⟨-94,75⟩,⟨⟨16263,4734⟩,⟨4656,265⟩,⟨1318,-336⟩⟩,⟨-84,-37⟩⟩,⟨⟨⟨-33,0⟩,⟨7,7⟩,⟨0,-7⟩⟩,⟨-13,0⟩,⟨⟨-33,0⟩,⟨7,7⟩,⟨0,-7⟩⟩,⟨-6,0⟩⟩,⟨⟨⟨-3219,-1530⟩,⟨672,-736⟩,⟨165,234⟩⟩,⟨29,-20⟩,⟨⟨-3219,-1530⟩,⟨672,-736⟩,⟨165,234⟩⟩,⟨-1,3⟩⟩,⟨⟨⟨-1685,1888⟩,⟨-387,-605⟩,⟨195,-67⟩⟩,⟨1,30⟩,⟨⟨-1685,1888⟩,⟨-387,-605⟩,⟨195,-67⟩⟩,⟨6,-14⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma pre0 : ∀ i, prepared (1 : Cb (⟨29,29⟩:G) ⟨1,0⟩) ⟨29,29⟩ ⟨0,-4758586568⟩ (picked vs0 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma inject0 : ∀ i j, Arrives (picked vs0 i).w (picked vs0 j) → i=j := by
  apply injectTags _ (⟨64,110,50⟩ : Place 241) (⟨64,168,27⟩ : Place 241) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma loc0 : ∀ i : Fin 25, (test left ⟨29,29⟩ ⟨0,-4758586568⟩ (picked vs0 i).w && test right ⟨29,29⟩ ⟨0,-4758586568⟩ (picked vs0 i).w) = true → i.val ∈ [0, 2, 3, 5, 6, 8, 11, 13, 14, 16, 17, 19, 20, 22, 24] := by decide +kernel
def vs1 : List (Rep ⟨29,29⟩ ⟨1,0⟩) := [⟨⟨⟨-4402,-2851⟩,⟨-1754,-1220⟩,⟨-419,-213⟩⟩,⟨66,-129⟩,⟨⟨1,0⟩,⟨0,1⟩,⟨0,0⟩⟩,⟨60,-34⟩⟩,⟨⟨⟨-5868,1439⟩,⟨165,-1696⟩,⟨444,166⟩⟩,⟨15,84⟩,⟨⟨-1,-1⟩,⟨-1,0⟩,⟨0,0⟩⟩,⟨-3,-13⟩⟩,⟨⟨⟨5165,1766⟩,⟨-851,1531⟩,⟨-344,-294⟩⟩,⟨57,-30⟩,⟨⟨1,0⟩,⟨0,1⟩,⟨0,0⟩⟩,⟨-30,-7⟩⟩,⟨⟨⟨-34376,-88019⟩,⟨23461,-9867⟩,⟨289,5526⟩⟩,⟨630,177⟩,⟨⟨-1,0⟩,⟨0,1⟩,⟨0,0⟩⟩,⟨181,120⟩⟩,⟨⟨⟨-5135,982⟩,⟨1249,666⟩,⟨-68,-381⟩⟩,⟨-45,-12⟩,⟨⟨-1,0⟩,⟨0,1⟩,⟨0,0⟩⟩,⟨-11,-36⟩⟩,⟨⟨⟨56205,55142⟩,⟨951,-23033⟩,⟨-4555,4385⟩⟩,⟨-81,-240⟩,⟨⟨-1,-1⟩,⟨1,-1⟩,⟨0,0⟩⟩,⟨-101,186⟩⟩,⟨⟨⟨-28389,-15822⟩,⟨4268,-8785⟩,⟨2193,2747⟩⟩,⟨-126,129⟩,⟨⟨0,0⟩,⟨1,0⟩,⟨0,0⟩⟩,⟨-32,-93⟩⟩,⟨⟨⟨-4768,7869⟩,⟨3959,-626⟩,⟨-1045,-301⟩⟩,⟨39,-60⟩,⟨⟨-1,1⟩,⟨1,-1⟩,⟨0,0⟩⟩,⟨0,1⟩⟩,⟨⟨⟨-7576,107⟩,⟨-1266,869⟩,⟨-438,543⟩⟩,⟨-30,-111⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨18,61⟩⟩,⟨⟨⟨582,-877⟩,⟨448,-254⟩,⟨52,4⟩⟩,⟨-42,57⟩,⟨⟨-1,-1⟩,⟨-1,1⟩,⟨0,0⟩⟩,⟨-12,4⟩⟩,⟨⟨⟨1887,2606⟩,⟨-588,317⟩,⟨9,307⟩⟩,⟨132,75⟩,⟨⟨-1,-1⟩,⟨-1,0⟩,⟨0,0⟩⟩,⟨6,-70⟩⟩,⟨⟨⟨-374,833⟩,⟨243,47⟩,⟨-30,-19⟩⟩,⟨12,-27⟩,⟨⟨0,1⟩,⟨1,0⟩,⟨0,0⟩⟩,⟨-4,6⟩⟩,⟨⟨⟨4555,9124⟩,⟨-1196,-953⟩,⟨764,-760⟩⟩,⟨-186,81⟩,⟨⟨-1,0⟩,⟨1,-1⟩,⟨0,0⟩⟩,⟨2,84⟩⟩,⟨⟨⟨-39828,-14153⟩,⟨6684,-9586⟩,⟨2341,2542⟩⟩,⟨-90,-39⟩,⟨⟨1,1⟩,⟨-1,1⟩,⟨0,0⟩⟩,⟨-23,-57⟩⟩,⟨⟨⟨-11071,6756⟩,⟨918,-1440⟩,⟨1452,572⟩⟩,⟨297,132⟩,⟨⟨-1,1⟩,⟨1,0⟩,⟨0,0⟩⟩,⟨79,-51⟩⟩,⟨⟨⟨1400,347⟩,⟨-236,108⟩,⟨-57,-8⟩⟩,⟨-24,-45⟩,⟨⟨1,0⟩,⟨-1,0⟩,⟨0,0⟩⟩,⟨-19,-12⟩⟩,⟨⟨⟨3902,3225⟩,⟨-203,-601⟩,⟨-29,410⟩⟩,⟨78,-33⟩,⟨⟨-1,1⟩,⟨1,1⟩,⟨0,0⟩⟩,⟨-39,-1⟩⟩,⟨⟨⟨-337,-534⟩,⟨-237,-86⟩,⟨-50,7⟩⟩,⟨-15,-36⟩,⟨⟨-1,1⟩,⟨-1,1⟩,⟨0,0⟩⟩,⟨-1,12⟩⟩,⟨⟨⟨-228371,1952⟩,⟨15828,-64207⟩,⟨16581,9266⟩⟩,⟨147,180⟩,⟨⟨0,1⟩,⟨1,0⟩,⟨0,0⟩⟩,⟨-13,6⟩⟩,⟨⟨⟨-6305,7844⟩,⟨1506,-466⟩,⟨-807,-148⟩⟩,⟨75,54⟩,⟨⟨0,1⟩,⟨1,0⟩,⟨0,0⟩⟩,⟨-43,-39⟩⟩,⟨⟨⟨-75864,44461⟩,⟨-29921,7461⟩,⟨-3926,1772⟩⟩,⟨0,219⟩,⟨⟨1,1⟩,⟨1,1⟩,⟨0,0⟩⟩,⟨16,-27⟩⟩,⟨⟨⟨-1327,-720⟩,⟨11,-524⟩,⟨182,146⟩⟩,⟨-24,75⟩,⟨⟨-1,1⟩,⟨1,-1⟩,⟨0,0⟩⟩,⟨6,-17⟩⟩,⟨⟨⟨-3558,4589⟩,⟨-621,279⟩,⟨148,-714⟩⟩,⟨150,-117⟩,⟨⟨-1,-1⟩,⟨0,1⟩,⟨0,0⟩⟩,⟨-13,0⟩⟩,⟨⟨⟨132647,-62190⟩,⟨7465,41825⟩,⟨-12275,-1048⟩⟩,⟨-21,30⟩,⟨⟨-1,1⟩,⟨1,1⟩,⟨0,0⟩⟩,⟨-12,-10⟩⟩,⟨⟨⟨-4973,-23314⟩,⟨-2769,-5715⟩,⟨-1202,-1562⟩⟩,⟨75,-102⟩,⟨⟨0,1⟩,⟨-1,1⟩,⟨0,0⟩⟩,⟨9,-7⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma pre1 : ∀ i, prepared (obj ⟨29,29⟩ ⟨1,0⟩ ⟨2,2⟩ ⟨0,-4758586568⟩) ⟨29,29⟩ ⟨0,-4758586568⟩ (picked vs1 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma inject1 : ∀ i j, Arrives (picked vs1 i).w (picked vs1 j) → i=j := by
  apply injectTags _ (⟨64,110,50⟩ : Place 241) (⟨64,168,27⟩ : Place 241) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma loc1 : ∀ i : Fin 25, (test left ⟨29,29⟩ ⟨0,-4758586568⟩ (picked vs1 i).w && test right ⟨29,29⟩ ⟨0,-4758586568⟩ (picked vs1 i).w) = true → i.val ∈ [0, 2, 3, 5, 6, 8, 11, 13, 14, 16, 17, 19, 20, 22, 24] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma cut0 : Reject ⟨29,29⟩ ⟨0,-4758586568⟩ (3*(picked vs0 0).t) (picked vs0 0).w := by
  apply rejectLarge _ _ _ ⟨0,4758586568⟩ ⟨0,4758586568⟩ _ ⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩ 4793
  case ho => exact fixLost ((⟨1,-1⟩:G)^6*(⟨5,2⟩:G)^6*(⟨5,-2⟩:G)^6) ((⟨1,-1⟩:G)^6*(⟨5,2⟩:G)^6*(⟨5,-2⟩:G)^6) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^6) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,2⟩:G)^6) (by decide) (by decide) (by decide) ⟨5,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨14892,-3253⟩ (by decide))) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,-2⟩:G)^6) (by decide) (by decide) (by decide) ⟨5,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨3307,20157⟩ (by decide)))
  case cut => exact (scalarRule _ _ (by decide))
  case hb => exact cpCert ⟨1,0⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma cut2 : Reject ⟨29,29⟩ ⟨0,-4758586568⟩ (3*(picked vs0 2).t) (picked vs0 2).w := by
  apply rejectLarge _ _ _ ⟨0,4758586568⟩ ⟨0,4758586568⟩ _ ⟨⟨671749976,2330915481⟩,⟨1577927381,-1577752449⟩,⟨964956882,-253730314⟩⟩ 117667
  case ho => exact fixLost ((⟨1,-1⟩:G)^6*(⟨5,2⟩:G)^6*(⟨5,-2⟩:G)^6) ((⟨1,-1⟩:G)^6*(⟨5,2⟩:G)^6*(⟨5,-2⟩:G)^6) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^6) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,2⟩:G)^6) (by decide) (by decide) (by decide) ⟨5,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨14892,-3253⟩ (by decide))) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,-2⟩:G)^6) (by decide) (by decide) (by decide) ⟨5,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨3307,20157⟩ (by decide)))
  case cut => exact (rule _ _ _ ⟨⟨1031,45⟩,⟨-636,261⟩,⟨516,-746⟩⟩ ⟨⟨504,-262⟩,⟨769,-349⟩,⟨866,1287⟩⟩ ⟨⟨303,395⟩,⟨-555,1490⟩,⟨1147,1109⟩⟩ ⟨630,-64⟩ ⟨54,-583⟩ ⟨1046,-451⟩ (by decide +kernel))
  case hb => exact cpCert ⟨3245818609,-1722487856⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma cut3 : Reject ⟨29,29⟩ ⟨0,-4758586568⟩ (3*(picked vs0 3).t) (picked vs0 3).w := by
  apply rejectLarge _ _ _ ⟨0,4758586568⟩ ⟨0,4758586568⟩ _ ⟨⟨-2147296869,-650019986⟩,⟨-661047408,2224489184⟩,⟨-2353190174,1544306797⟩⟩ 165270
  case ho => exact fixLost ((⟨1,-1⟩:G)^6*(⟨5,2⟩:G)^6*(⟨5,-2⟩:G)^6) ((⟨1,-1⟩:G)^6*(⟨5,2⟩:G)^6*(⟨5,-2⟩:G)^6) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^6) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,2⟩:G)^6) (by decide) (by decide) (by decide) ⟨5,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨14892,-3253⟩ (by decide))) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,-2⟩:G)^6) (by decide) (by decide) (by decide) ⟨5,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨3307,20157⟩ (by decide)))
  case cut => exact (rule _ _ _ ⟨⟨150,-760⟩,⟨-504,-937⟩,⟨656,-166⟩⟩ ⟨⟨936,-764⟩,⟨-567,-364⟩,⟨-740,136⟩⟩ ⟨⟨-597,-1164⟩,⟨1802,-360⟩,⟨-936,13⟩⟩ ⟨512,-66⟩ ⟨-305,-44⟩ ⟨1189,-487⟩ (by decide +kernel))
  case hb => exact cpCert ⟨-350484751,524372232⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma cut5 : Reject ⟨29,29⟩ ⟨0,-4758586568⟩ (3*(picked vs0 5).t) (picked vs0 5).w := by
  apply rejectLarge _ _ _ ⟨0,4758586568⟩ ⟨0,4758586568⟩ _ ⟨⟨-261978686,2305667337⟩,⟨-1479030274,-1946526280⟩,⟨910643770,-803517386⟩⟩ 91740
  case ho => exact fixLost ((⟨1,-1⟩:G)^6*(⟨5,2⟩:G)^6*(⟨5,-2⟩:G)^6) ((⟨1,-1⟩:G)^6*(⟨5,2⟩:G)^6*(⟨5,-2⟩:G)^6) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^6) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,2⟩:G)^6) (by decide) (by decide) (by decide) ⟨5,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨14892,-3253⟩ (by decide))) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,-2⟩:G)^6) (by decide) (by decide) (by decide) ⟨5,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨3307,20157⟩ (by decide)))
  case cut => exact (rule _ _ _ ⟨⟨250,154⟩,⟨232,378⟩,⟨684,367⟩⟩ ⟨⟨1640,868⟩,⟨368,-504⟩,⟨-445,-429⟩⟩ ⟨⟨-280,-562⟩,⟨1922,1115⟩,⟨-1072,-55⟩⟩ ⟨-145,-187⟩ ⟨746,989⟩ ⟨-1067,68⟩ (by decide +kernel))
  case hb => exact cpCert ⟨2472511369,243215216⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma cut6 : Reject ⟨29,29⟩ ⟨0,-4758586568⟩ (3*(picked vs0 6).t) (picked vs0 6).w := by
  apply rejectLarge _ _ _ ⟨0,4758586568⟩ ⟨0,4758586568⟩ _ ⟨⟨-1583026187,339470436⟩,⟨-407613971,-1608345425⟩,⟨-1990797079,-1756811137⟩⟩ 68052
  case ho => exact fixLost ((⟨1,-1⟩:G)^6*(⟨5,2⟩:G)^6*(⟨5,-2⟩:G)^6) ((⟨1,-1⟩:G)^6*(⟨5,2⟩:G)^6*(⟨5,-2⟩:G)^6) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^6) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,2⟩:G)^6) (by decide) (by decide) (by decide) ⟨5,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨14892,-3253⟩ (by decide))) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,-2⟩:G)^6) (by decide) (by decide) (by decide) ⟨5,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨3307,20157⟩ (by decide)))
  case cut => exact (rule _ _ _ ⟨⟨823,-145⟩,⟨921,205⟩,⟨-569,-688⟩⟩ ⟨⟨658,-1252⟩,⟨136,-245⟩,⟨995,464⟩⟩ ⟨⟨-543,-405⟩,⟨1875,74⟩,⟨824,-266⟩⟩ ⟨276,289⟩ ⟨-123,469⟩ ⟨-737,369⟩ (by decide +kernel))
  case hb => exact cpCert ⟨594823321,1891153752⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma cut8 : Reject ⟨29,29⟩ ⟨0,-4758586568⟩ (3*(picked vs0 8).t) (picked vs0 8).w := by
  apply rejectLarge _ _ _ ⟨0,4758586568⟩ ⟨0,4758586568⟩ _ ⟨⟨378607521,-1282655254⟩,⟨2200902723,1078563618⟩,⟨-1690541090,-1779130558⟩⟩ 129469
  case ho => exact fixLost ((⟨1,-1⟩:G)^6*(⟨5,2⟩:G)^6*(⟨5,-2⟩:G)^6) ((⟨1,-1⟩:G)^6*(⟨5,2⟩:G)^6*(⟨5,-2⟩:G)^6) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^6) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,2⟩:G)^6) (by decide) (by decide) (by decide) ⟨5,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨14892,-3253⟩ (by decide))) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,-2⟩:G)^6) (by decide) (by decide) (by decide) ⟨5,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨3307,20157⟩ (by decide)))
  case cut => exact (rule _ _ _ ⟨⟨834,-953⟩,⟨-312,249⟩,⟨-1233,22⟩⟩ ⟨⟨-1182,-97⟩,⟨-502,643⟩,⟨851,167⟩⟩ ⟨⟨-702,625⟩,⟨-518,-511⟩,⟨-2134,428⟩⟩ ⟨197,-55⟩ ⟨117,738⟩ ⟨531,-907⟩ (by decide +kernel))
  case hb => exact cpCert ⟨337117889,828709536⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma cut11 : Reject ⟨29,29⟩ ⟨0,-4758586568⟩ (3*(picked vs0 11).t) (picked vs0 11).w := by
  apply rejectLarge _ _ _ ⟨0,4758586568⟩ ⟨0,4758586568⟩ _ ⟨⟨-158318287,0⟩,⟨129850247,129850247⟩,⟨0,1862941929⟩⟩ 166809
  case ho => exact fixLost ((⟨1,-1⟩:G)^6*(⟨5,2⟩:G)^6*(⟨5,-2⟩:G)^6) ((⟨1,-1⟩:G)^6*(⟨5,2⟩:G)^6*(⟨5,-2⟩:G)^6) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^6) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,2⟩:G)^6) (by decide) (by decide) (by decide) ⟨5,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨14892,-3253⟩ (by decide))) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,-2⟩:G)^6) (by decide) (by decide) (by decide) ⟨5,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨3307,20157⟩ (by decide)))
  case cut => exact (rule _ _ _ ⟨⟨0,109⟩,⟨63,63⟩,⟨777,0⟩⟩ ⟨⟨0,-2419⟩,⟨85,85⟩,⟨61,0⟩⟩ ⟨⟨727,727⟩,⟨2383,0⟩,⟨-536,536⟩⟩ ⟨304,0⟩ ⟨109,0⟩ ⟨-169,169⟩ (by decide +kernel))
  case hb => exact cpCert ⟨201075801,0⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma cut13 : Reject ⟨29,29⟩ ⟨0,-4758586568⟩ (3*(picked vs0 13).t) (picked vs0 13).w := by
  apply rejectLarge _ _ _ ⟨0,4758586568⟩ ⟨0,4758586568⟩ _ ⟨⟨-774334603,-1712203736⟩,⟨2349524117,-712009482⟩,⟨-1066114944,-1710958378⟩⟩ 113594
  case ho => exact fixLost ((⟨1,-1⟩:G)^6*(⟨5,2⟩:G)^6*(⟨5,-2⟩:G)^6) ((⟨1,-1⟩:G)^6*(⟨5,2⟩:G)^6*(⟨5,-2⟩:G)^6) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^6) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,2⟩:G)^6) (by decide) (by decide) (by decide) ⟨5,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨14892,-3253⟩ (by decide))) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,-2⟩:G)^6) (by decide) (by decide) (by decide) ⟨5,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨3307,20157⟩ (by decide)))
  case cut => exact (rule _ _ _ ⟨⟨725,555⟩,⟨627,259⟩,⟨700,233⟩⟩ ⟨⟨1223,-88⟩,⟨-501,424⟩,⟨-987,-605⟩⟩ ⟨⟨41,-937⟩,⟨-1181,837⟩,⟨1003,-455⟩⟩ ⟨-621,-357⟩ ⟨349,411⟩ ⟨469,1190⟩ (by decide +kernel))
  case hb => exact cpCert ⟨-576185943,1965125496⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma cut14 : Reject ⟨29,29⟩ ⟨0,-4758586568⟩ (3*(picked vs0 14).t) (picked vs0 14).w := by
  apply rejectLarge _ _ _ ⟨0,4758586568⟩ ⟨0,4758586568⟩ _ ⟨⟨1141268839,671749976⟩,⟨-388280739,-388105807⟩,⟨-2125562970,1414336402⟩⟩ 117667
  case ho => exact fixLost ((⟨1,-1⟩:G)^6*(⟨5,2⟩:G)^6*(⟨5,-2⟩:G)^6) ((⟨1,-1⟩:G)^6*(⟨5,2⟩:G)^6*(⟨5,-2⟩:G)^6) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^6) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,2⟩:G)^6) (by decide) (by decide) (by decide) ⟨5,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨14892,-3253⟩ (by decide))) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,-2⟩:G)^6) (by decide) (by decide) (by decide) ⟨5,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨3307,20157⟩ (by decide)))
  case cut => exact (rule _ _ _ ⟨⟨1031,-45⟩,⟨-261,636⟩,⟨-516,-746⟩⟩ ⟨⟨504,262⟩,⟨349,-769⟩,⟨-866,1287⟩⟩ ⟨⟨-303,395⟩,⟨1490,-555⟩,⟨1147,-1109⟩⟩ ⟨284,-779⟩ ⟨-664,3⟩ ⟨812,478⟩ (by decide +kernel))
  case hb => exact cpCert ⟨-2056171967,3036098712⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma cut16 : Reject ⟨29,29⟩ ⟨0,-4758586568⟩ (3*(picked vs0 16).t) (picked vs0 16).w := by
  apply rejectLarge _ _ _ ⟨0,4758586568⟩ ⟨0,4758586568⟩ _ ⟨⟨-1729273298,957650227⟩,⟨-661047408,-2224489184⟩,⟨354660155,26103110⟩⟩ 165270
  case ho => exact fixLost ((⟨1,-1⟩:G)^6*(⟨5,2⟩:G)^6*(⟨5,-2⟩:G)^6) ((⟨1,-1⟩:G)^6*(⟨5,2⟩:G)^6*(⟨5,-2⟩:G)^6) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^6) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,2⟩:G)^6) (by decide) (by decide) (by decide) ⟨5,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨14892,-3253⟩ (by decide))) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,-2⟩:G)^6) (by decide) (by decide) (by decide) ⟨5,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨3307,20157⟩ (by decide)))
  case cut => exact (rule _ _ _ ⟨⟨-150,-760⟩,⟨-937,-504⟩,⟨656,166⟩⟩ ⟨⟨936,764⟩,⟨364,567⟩,⟨740,136⟩⟩ ⟨⟨-597,1164⟩,⟨360,-1802⟩,⟨936,13⟩⟩ ⟨770,-150⟩ ⟨-324,225⟩ ⟨-455,840⟩ (by decide +kernel))
  case hb => exact cpCert ⟨1540131393,524372232⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma cut17 : Reject ⟨29,29⟩ ⟨0,-4758586568⟩ (3*(picked vs0 17).t) (picked vs0 17).w := by
  apply rejectLarge _ _ _ ⟨0,4758586568⟩ ⟨0,4758586568⟩ _ ⟨⟨1840680583,-81314444⟩,⟨2247695883,-2262700191⟩,⟨-662560851,884584979⟩⟩ 110243
  case ho => exact fixLost ((⟨1,-1⟩:G)^6*(⟨5,2⟩:G)^6*(⟨5,-2⟩:G)^6) ((⟨1,-1⟩:G)^6*(⟨5,2⟩:G)^6*(⟨5,-2⟩:G)^6) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^6) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,2⟩:G)^6) (by decide) (by decide) (by decide) ⟨5,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨14892,-3253⟩ (by decide))) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,-2⟩:G)^6) (by decide) (by decide) (by decide) ⟨5,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨3307,20157⟩ (by decide)))
  case cut => exact (rule _ _ _ ⟨⟨-425,-429⟩,⟨1228,-330⟩,⟨818,191⟩⟩ ⟨⟨151,-1015⟩,⟨-1449,226⟩,⟨504,-264⟩⟩ ⟨⟨811,-639⟩,⟨381,-454⟩,⟨-1468,-90⟩⟩ ⟨-773,-102⟩ ⟨531,557⟩ ⟨-917,-488⟩ (by decide +kernel))
  case hb => exact cpCert ⟨-143361903,-1875961856⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma cut19 : Reject ⟨29,29⟩ ⟨0,-4758586568⟩ (3*(picked vs0 19).t) (picked vs0 19).w := by
  apply rejectLarge _ _ _ ⟨0,4758586568⟩ ⟨0,4758586568⟩ _ ⟨⟨-1806496892,-1239401213⟩,⟨1690508091,643286144⟩,⟨-2124751418,1201517891⟩⟩ 44773
  case ho => exact fixLost ((⟨1,-1⟩:G)^6*(⟨5,2⟩:G)^6*(⟨5,-2⟩:G)^6) ((⟨1,-1⟩:G)^6*(⟨5,2⟩:G)^6*(⟨5,-2⟩:G)^6) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^6) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,2⟩:G)^6) (by decide) (by decide) (by decide) ⟨5,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨14892,-3253⟩ (by decide))) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,-2⟩:G)^6) (by decide) (by decide) (by decide) ⟨5,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨3307,20157⟩ (by decide)))
  case cut => exact (rule _ _ _ ⟨⟨-1109,550⟩,⟨-892,312⟩,⟨797,532⟩⟩ ⟨⟨1011,-55⟩,⟨-936,591⟩,⟨956,339⟩⟩ ⟨⟨-985,262⟩,⟨-194,-795⟩,⟨1028,-916⟩⟩ ⟨34,285⟩ ⟨-69,1323⟩ ⟨517,-253⟩ (by decide +kernel))
  case hb => exact cpCert ⟨1792228545,-3163781728⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma cut20 : Reject ⟨29,29⟩ ⟨0,-4758586568⟩ (3*(picked vs0 20).t) (picked vs0 20).w := by
  apply rejectLarge _ _ _ ⟨0,4758586568⟩ ⟨0,4758586568⟩ _ ⟨⟨774334603,-1712203736⟩,⟨712009482,-2349524117⟩,⟨-1066114944,1710958378⟩⟩ 113594
  case ho => exact fixLost ((⟨1,-1⟩:G)^6*(⟨5,2⟩:G)^6*(⟨5,-2⟩:G)^6) ((⟨1,-1⟩:G)^6*(⟨5,2⟩:G)^6*(⟨5,-2⟩:G)^6) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^6) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,2⟩:G)^6) (by decide) (by decide) (by decide) ⟨5,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨14892,-3253⟩ (by decide))) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,-2⟩:G)^6) (by decide) (by decide) (by decide) ⟨5,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨3307,20157⟩ (by decide)))
  case cut => exact (rule _ _ _ ⟨⟨725,-555⟩,⟨-259,-627⟩,⟨-700,233⟩⟩ ⟨⟨-1223,-88⟩,⟨424,-501⟩,⟨-987,605⟩⟩ ⟨⟨41,937⟩,⟨-837,1181⟩,⟨-1003,-455⟩⟩ ⟨-621,357⟩ ⟨-349,411⟩ ⟨469,-1190⟩ (by decide +kernel))
  case hb => exact cpCert ⟨-576185943,-1965125496⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma cut22 : Reject ⟨29,29⟩ ⟨0,-4758586568⟩ (3*(picked vs0 22).t) (picked vs0 22).w := by
  apply rejectLarge _ _ _ ⟨0,4758586568⟩ ⟨0,4758586568⟩ _ ⟨⟨430139857,0⟩,⟨1208535518,1208535518⟩,⟨0,880569491⟩⟩ 28312
  case ho => exact fixLost ((⟨1,-1⟩:G)^6*(⟨5,2⟩:G)^6*(⟨5,-2⟩:G)^6) ((⟨1,-1⟩:G)^6*(⟨5,2⟩:G)^6*(⟨5,-2⟩:G)^6) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^6) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,2⟩:G)^6) (by decide) (by decide) (by decide) ⟨5,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨14892,-3253⟩ (by decide))) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,-2⟩:G)^6) (by decide) (by decide) (by decide) ⟨5,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨3307,20157⟩ (by decide)))
  case cut => exact (rule _ _ _ ⟨⟨0,-524⟩,⟨80,80⟩,⟨-196,0⟩⟩ ⟨⟨-861,-861⟩,⟨-75,0⟩,⟨1453,-1453⟩⟩ ⟨⟨0,353⟩,⟨2418,2418⟩,⟨1037,0⟩⟩ ⟨-43,0⟩ ⟨172,-172⟩ ⟨1452,0⟩ (by decide +kernel))
  case hb => exact cpCert ⟨2931978905,0⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma cut24 : Reject ⟨29,29⟩ ⟨0,-4758586568⟩ (3*(picked vs0 24).t) (picked vs0 24).w := by
  apply rejectLarge _ _ _ ⟨0,4758586568⟩ ⟨0,4758586568⟩ _ ⟨⟨1583026187,339470436⟩,⟨1608345425,407613971⟩,⟨-1990797079,1756811137⟩⟩ 68052
  case ho => exact fixLost ((⟨1,-1⟩:G)^6*(⟨5,2⟩:G)^6*(⟨5,-2⟩:G)^6) ((⟨1,-1⟩:G)^6*(⟨5,2⟩:G)^6*(⟨5,-2⟩:G)^6) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^6) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,2⟩:G)^6) (by decide) (by decide) (by decide) ⟨5,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨14892,-3253⟩ (by decide))) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,-2⟩:G)^6) (by decide) (by decide) (by decide) ⟨5,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨3307,20157⟩ (by decide)))
  case cut => exact (rule _ _ _ ⟨⟨-823,-145⟩,⟨205,921⟩,⟨-569,688⟩⟩ ⟨⟨658,1252⟩,⟨245,-136⟩,⟨-995,464⟩⟩ ⟨⟨543,-405⟩,⟨74,1875⟩,⟨824,266⟩⟩ ⟨-276,289⟩ ⟨-123,-469⟩ ⟨737,369⟩ (by decide +kernel))
  case hb => exact cpCert ⟨594823321,-1891153752⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma cut25 : Reject ⟨29,29⟩ ⟨0,-4758586568⟩ (3*(picked vs1 0).t) (picked vs1 0).w := by
  apply rejectLarge _ _ _ ⟨0,4758586568⟩ ⟨0,4758586568⟩ _ ⟨⟨-288348502,2138123011⟩,⟨146220752,1685806958⟩,⟨1325600061,1764285983⟩⟩ 164027
  case ho => exact fixLost ((⟨1,-1⟩:G)^6*(⟨5,2⟩:G)^6*(⟨5,-2⟩:G)^6) ((⟨1,-1⟩:G)^6*(⟨5,2⟩:G)^6*(⟨5,-2⟩:G)^6) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^6) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,2⟩:G)^6) (by decide) (by decide) (by decide) ⟨5,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨14892,-3253⟩ (by decide))) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,-2⟩:G)^6) (by decide) (by decide) (by decide) ⟨5,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨3307,20157⟩ (by decide)))
  case cut => exact (rule _ _ _ ⟨⟨554,-940⟩,⟨-2,-924⟩,⟨493,759⟩⟩ ⟨⟨40,182⟩,⟨-703,60⟩,⟨1442,792⟩⟩ ⟨⟨-287,1387⟩,⟨792,-950⟩,⟨844,103⟩⟩ ⟨671,-572⟩ ⟨515,19⟩ ⟨380,48⟩ (by decide +kernel))
  case hb => exact cpCert ⟨21755153,1425764984⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma cut27 : Reject ⟨29,29⟩ ⟨0,-4758586568⟩ (3*(picked vs1 2).t) (picked vs1 2).w := by
  apply rejectLarge _ _ _ ⟨0,4758586568⟩ ⟨0,4758586568⟩ _ ⟨⟨722714513,1969095270⟩,⟨559247863,932943057⟩,⟨1312665988,-633597248⟩⟩ 129378
  case ho => exact fixLost ((⟨1,-1⟩:G)^6*(⟨5,2⟩:G)^6*(⟨5,-2⟩:G)^6) ((⟨1,-1⟩:G)^6*(⟨5,2⟩:G)^6*(⟨5,-2⟩:G)^6) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^6) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,2⟩:G)^6) (by decide) (by decide) (by decide) ⟨5,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨14892,-3253⟩ (by decide))) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,-2⟩:G)^6) (by decide) (by decide) (by decide) ⟨5,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨3307,20157⟩ (by decide)))
  case cut => exact (rule _ _ _ ⟨⟨22,-692⟩,⟨465,-403⟩,⟨372,173⟩⟩ ⟨⟨112,1104⟩,⟨764,-608⟩,⟨749,-111⟩⟩ ⟨⟨1307,339⟩,⟨-1822,171⟩,⟨1445,1313⟩⟩ ⟨-54,-549⟩ ⟨162,39⟩ ⟨425,-384⟩ (by decide +kernel))
  case hb => exact cpCert ⟨594823321,-1891153752⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma cut28 : Reject ⟨29,29⟩ ⟨0,-4758586568⟩ (3*(picked vs1 3).t) (picked vs1 3).w := by
  apply rejectLarge _ _ _ ⟨0,4758586568⟩ ⟨0,4758586568⟩ _ ⟨⟨-473687780,2260222557⟩,⟨-1883753812,1036091510⟩,⟨723567423,96780828⟩⟩ 452210
  case ho => exact fixLost ((⟨1,-1⟩:G)^6*(⟨5,2⟩:G)^6*(⟨5,-2⟩:G)^6) ((⟨1,-1⟩:G)^6*(⟨5,2⟩:G)^6*(⟨5,-2⟩:G)^6) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^6) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,2⟩:G)^6) (by decide) (by decide) (by decide) ⟨5,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨14892,-3253⟩ (by decide))) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,-2⟩:G)^6) (by decide) (by decide) (by decide) ⟨5,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨3307,20157⟩ (by decide)))
  case cut => exact (rule _ _ _ ⟨⟨293,582⟩,⟨-648,-1229⟩,⟨952,13⟩⟩ ⟨⟨678,-1123⟩,⟨-416,-970⟩,⟨315,-458⟩⟩ ⟨⟨-97,-474⟩,⟨1194,1121⟩,⟨1092,595⟩⟩ ⟨448,-363⟩ ⟨664,-899⟩ ⟨-70,328⟩ (by decide +kernel))
  case hb => exact cpCert ⟨-2278755383,1810699960⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma cut30 : Reject ⟨29,29⟩ ⟨0,-4758586568⟩ (3*(picked vs1 5).t) (picked vs1 5).w := by
  apply rejectLarge _ _ _ ⟨0,4758586568⟩ ⟨0,4758586568⟩ _ ⟨⟨-1161585427,274292250⟩,⟨508686687,608684087⟩,⟨-690914305,238633⟩⟩ 309771
  case ho => exact fixLost ((⟨1,-1⟩:G)^6*(⟨5,2⟩:G)^6*(⟨5,-2⟩:G)^6) ((⟨1,-1⟩:G)^6*(⟨5,2⟩:G)^6*(⟨5,-2⟩:G)^6) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^6) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,2⟩:G)^6) (by decide) (by decide) (by decide) ⟨5,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨14892,-3253⟩ (by decide))) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,-2⟩:G)^6) (by decide) (by decide) (by decide) ⟨5,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨3307,20157⟩ (by decide)))
  case cut => exact (rule _ _ _ ⟨⟨-1311,-697⟩,⟨56,923⟩,⟨-316,-18⟩⟩ ⟨⟨-609,115⟩,⟨-906,-340⟩,⟨1072,459⟩⟩ ⟨⟨-355,-379⟩,⟨827,1148⟩,⟨930,686⟩⟩ ⟨203,-294⟩ ⟨-282,67⟩ ⟨201,85⟩ (by decide +kernel))
  case hb => exact cpCert ⟨967063225,-1225398752⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma cut31 : Reject ⟨29,29⟩ ⟨0,-4758586568⟩ (3*(picked vs1 6).t) (picked vs1 6).w := by
  apply rejectLarge _ _ _ ⟨0,4758586568⟩ ⟨0,4758586568⟩ _ ⟨⟨-525829738,-1169412837⟩,⟨-273424384,-288250413⟩,⟨-776233768,-1799746859⟩⟩ 316820
  case ho => exact fixLost ((⟨1,-1⟩:G)^6*(⟨5,2⟩:G)^6*(⟨5,-2⟩:G)^6) ((⟨1,-1⟩:G)^6*(⟨5,2⟩:G)^6*(⟨5,-2⟩:G)^6) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^6) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,2⟩:G)^6) (by decide) (by decide) (by decide) ⟨5,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨14892,-3253⟩ (by decide))) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,-2⟩:G)^6) (by decide) (by decide) (by decide) ⟨5,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨3307,20157⟩ (by decide)))
  case cut => exact (rule _ _ _ ⟨⟨-492,-1254⟩,⟨553,73⟩,⟨313,27⟩⟩ ⟨⟨143,644⟩,⟨609,1128⟩,⟨952,-546⟩⟩ ⟨⟨123,514⟩,⟨1495,1033⟩,⟨-978,61⟩⟩ ⟨99,322⟩ ⟨-479,186⟩ ⟨123,-272⟩ (by decide +kernel))
  case hb => exact cpCert ⟨-401067335,-15565856⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma cut33 : Reject ⟨29,29⟩ ⟨0,-4758586568⟩ (3*(picked vs1 8).t) (picked vs1 8).w := by
  apply rejectLarge _ _ _ ⟨0,4758586568⟩ ⟨0,4758586568⟩ _ ⟨⟨1886284171,-979339840⟩,⟨-313546610,1260386725⟩,⟨1619922559,-329039931⟩⟩ 177417
  case ho => exact fixLost ((⟨1,-1⟩:G)^6*(⟨5,2⟩:G)^6*(⟨5,-2⟩:G)^6) ((⟨1,-1⟩:G)^6*(⟨5,2⟩:G)^6*(⟨5,-2⟩:G)^6) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^6) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,2⟩:G)^6) (by decide) (by decide) (by decide) ⟨5,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨14892,-3253⟩ (by decide))) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,-2⟩:G)^6) (by decide) (by decide) (by decide) ⟨5,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨3307,20157⟩ (by decide)))
  case cut => exact (rule _ _ _ ⟨⟨-756,603⟩,⟨-226,-39⟩,⟨-563,-130⟩⟩ ⟨⟨-203,705⟩,⟨-1278,724⟩,⟨1251,-28⟩⟩ ⟨⟨-875,-989⟩,⟨1507,299⟩,⟨96,1290⟩⟩ ⟨332,351⟩ ⟨-161,-381⟩ ⟨600,607⟩ (by decide +kernel))
  case hb => exact cpCert ⟨3245818609,-1722487856⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma cut36 : Reject ⟨29,29⟩ ⟨0,-4758586568⟩ (3*(picked vs1 11).t) (picked vs1 11).w := by
  apply rejectLarge _ _ _ ⟨0,4758586568⟩ ⟨0,4758586568⟩ _ ⟨⟨1905043904,-332513341⟩,⟨327988542,1504229196⟩,⟨2224277092,-1847475349⟩⟩ 78327
  case ho => exact fixLost ((⟨1,-1⟩:G)^6*(⟨5,2⟩:G)^6*(⟨5,-2⟩:G)^6) ((⟨1,-1⟩:G)^6*(⟨5,2⟩:G)^6*(⟨5,-2⟩:G)^6) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^6) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,2⟩:G)^6) (by decide) (by decide) (by decide) ⟨5,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨14892,-3253⟩ (by decide))) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,-2⟩:G)^6) (by decide) (by decide) (by decide) ⟨5,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨3307,20157⟩ (by decide)))
  case cut => exact (rule _ _ _ ⟨⟨-1091,926⟩,⟨350,-226⟩,⟨415,58⟩⟩ ⟨⟨126,-491⟩,⟨70,-1606⟩,⟨674,-249⟩⟩ ⟨⟨-560,598⟩,⟨639,14⟩,⟨-1272,-880⟩⟩ ⟨408,60⟩ ⟨-672,-747⟩ ⟨564,1079⟩ (by decide +kernel))
  case hb => exact cpCert ⟨-2056171967,3036098712⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma cut38 : Reject ⟨29,29⟩ ⟨0,-4758586568⟩ (3*(picked vs1 13).t) (picked vs1 13).w := by
  apply rejectLarge _ _ _ ⟨0,4758586568⟩ ⟨0,4758586568⟩ _ ⟨⟨-296001996,999793327⟩,⟨-540935373,-844165921⟩,⟨-2150854821,-1457393736⟩⟩ 233101
  case ho => exact fixLost ((⟨1,-1⟩:G)^6*(⟨5,2⟩:G)^6*(⟨5,-2⟩:G)^6) ((⟨1,-1⟩:G)^6*(⟨5,2⟩:G)^6*(⟨5,-2⟩:G)^6) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^6) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,2⟩:G)^6) (by decide) (by decide) (by decide) ⟨5,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨14892,-3253⟩ (by decide))) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,-2⟩:G)^6) (by decide) (by decide) (by decide) ⟨5,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨3307,20157⟩ (by decide)))
  case cut => exact (rule _ _ _ ⟨⟨-293,-377⟩,⟨-989,-31⟩,⟨-887,-667⟩⟩ ⟨⟨-564,-775⟩,⟨1449,400⟩,⟨-412,211⟩⟩ ⟨⟨-1229,-1201⟩,⟨-279,-408⟩,⟨790,408⟩⟩ ⟨714,-401⟩ ⟨-342,-355⟩ ⟨-514,-56⟩ (by decide +kernel))
  case hb => exact cpCert ⟨2107591281,997749392⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma cut39 : Reject ⟨29,29⟩ ⟨0,-4758586568⟩ (3*(picked vs1 14).t) (picked vs1 14).w := by
  apply rejectLarge _ _ _ ⟨0,4758586568⟩ ⟨0,4758586568⟩ _ ⟨⟨1452245361,-1279978076⟩,⟨55969074,684384512⟩,⟨-1958784976,-252797948⟩⟩ 257569
  case ho => exact fixLost ((⟨1,-1⟩:G)^6*(⟨5,2⟩:G)^6*(⟨5,-2⟩:G)^6) ((⟨1,-1⟩:G)^6*(⟨5,2⟩:G)^6*(⟨5,-2⟩:G)^6) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^6) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,2⟩:G)^6) (by decide) (by decide) (by decide) ⟨5,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨14892,-3253⟩ (by decide))) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,-2⟩:G)^6) (by decide) (by decide) (by decide) ⟨5,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨3307,20157⟩ (by decide)))
  case cut => exact (rule _ _ _ ⟨⟨-1274,594⟩,⟨521,-469⟩,⟨-390,-284⟩⟩ ⟨⟨-706,-756⟩,⟨91,-1274⟩,⟨580,419⟩⟩ ⟨⟨-354,-470⟩,⟨-311,645⟩,⟨1985,790⟩⟩ ⟨731,10⟩ ⟨-246,451⟩ ⟨-516,1106⟩ (by decide +kernel))
  case hb => exact cpCert ⟨568427361,-2261474408⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma cut41 : Reject ⟨29,29⟩ ⟨0,-4758586568⟩ (3*(picked vs1 16).t) (picked vs1 16).w := by
  apply rejectLarge _ _ _ ⟨0,4758586568⟩ ⟨0,4758586568⟩ _ ⟨⟨1417645354,-1941378807⟩,⟨-1113318526,-2155343674⟩,⟨967282363,2013600390⟩⟩ 157996
  case ho => exact fixLost ((⟨1,-1⟩:G)^6*(⟨5,2⟩:G)^6*(⟨5,-2⟩:G)^6) ((⟨1,-1⟩:G)^6*(⟨5,2⟩:G)^6*(⟨5,-2⟩:G)^6) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^6) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,2⟩:G)^6) (by decide) (by decide) (by decide) ⟨5,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨14892,-3253⟩ (by decide))) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,-2⟩:G)^6) (by decide) (by decide) (by decide) ⟨5,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨3307,20157⟩ (by decide)))
  case cut => exact (rule _ _ _ ⟨⟨-173,586⟩,⟨590,-334⟩,⟨-766,143⟩⟩ ⟨⟨-817,-1388⟩,⟨312,-1343⟩,⟨278,-287⟩⟩ ⟨⟨536,-571⟩,⟨-404,882⟩,⟨-1285,1008⟩⟩ ⟨-239,318⟩ ⟨152,1313⟩ ⟨-751,267⟩ (by decide +kernel))
  case hb => exact cpCert ⟨1534523113,-296722872⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma cut42 : Reject ⟨29,29⟩ ⟨0,-4758586568⟩ (3*(picked vs1 17).t) (picked vs1 17).w := by
  apply rejectLarge _ _ _ ⟨0,4758586568⟩ ⟨0,4758586568⟩ _ ⟨⟨466510164,1744464741⟩,⟨881071795,-1174878050⟩,⟨-1854547684,147554328⟩⟩ 72750
  case ho => exact fixLost ((⟨1,-1⟩:G)^6*(⟨5,2⟩:G)^6*(⟨5,-2⟩:G)^6) ((⟨1,-1⟩:G)^6*(⟨5,2⟩:G)^6*(⟨5,-2⟩:G)^6) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^6) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,2⟩:G)^6) (by decide) (by decide) (by decide) ⟨5,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨14892,-3253⟩ (by decide))) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,-2⟩:G)^6) (by decide) (by decide) (by decide) ⟨5,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨3307,20157⟩ (by decide)))
  case cut => exact (rule _ _ _ ⟨⟨651,-958⟩,⟨-148,-325⟩,⟨197,116⟩⟩ ⟨⟨207,146⟩,⟨-1484,-109⟩,⟨-1035,47⟩⟩ ⟨⟨-15,270⟩,⟨-916,345⟩,⟨1425,-1362⟩⟩ ⟨82,-227⟩ ⟨386,-67⟩ ⟨886,698⟩ (by decide +kernel))
  case hb => exact cpCert ⟨2102950473,-1964751536⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma cut44 : Reject ⟨29,29⟩ ⟨0,-4758586568⟩ (3*(picked vs1 19).t) (picked vs1 19).w := by
  apply rejectLarge _ _ _ ⟨0,4758586568⟩ ⟨0,4758586568⟩ _ ⟨⟨-1283748841,-2351470554⟩,⟨1129922459,-1112624921⟩,⟨-248052665,1738583388⟩⟩ 202073
  case ho => exact fixLost ((⟨1,-1⟩:G)^6*(⟨5,2⟩:G)^6*(⟨5,-2⟩:G)^6) ((⟨1,-1⟩:G)^6*(⟨5,2⟩:G)^6*(⟨5,-2⟩:G)^6) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^6) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,2⟩:G)^6) (by decide) (by decide) (by decide) ⟨5,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨14892,-3253⟩ (by decide))) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,-2⟩:G)^6) (by decide) (by decide) (by decide) ⟨5,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨3307,20157⟩ (by decide)))
  case cut => exact (rule _ _ _ ⟨⟨-472,597⟩,⟨75,-365⟩,⟨354,313⟩⟩ ⟨⟨-133,-511⟩,⟨-144,1198⟩,⟨1625,-721⟩⟩ ⟨⟨1482,-425⟩,⟨1296,-919⟩,⟨149,1372⟩⟩ ⟨81,-222⟩ ⟨1153,-208⟩ ⟨-1156,1026⟩ (by decide +kernel))
  case hb => exact cpCert ⟨-2393289855,893778320⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma cut45 : Reject ⟨29,29⟩ ⟨0,-4758586568⟩ (3*(picked vs1 20).t) (picked vs1 20).w := by
  apply rejectLarge _ _ _ ⟨0,4758586568⟩ ⟨0,4758586568⟩ _ ⟨⟨1316747784,-1816625681⟩,⟨1024942811,-103084463⟩,⟨-2070976056,-756088164⟩⟩ 516839
  case ho => exact fixLost ((⟨1,-1⟩:G)^6*(⟨5,2⟩:G)^6*(⟨5,-2⟩:G)^6) ((⟨1,-1⟩:G)^6*(⟨5,2⟩:G)^6*(⟨5,-2⟩:G)^6) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^6) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,2⟩:G)^6) (by decide) (by decide) (by decide) ⟨5,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨14892,-3253⟩ (by decide))) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,-2⟩:G)^6) (by decide) (by decide) (by decide) ⟨5,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨3307,20157⟩ (by decide)))
  case cut => exact (rule _ _ _ ⟨⟨-670,-782⟩,⟨-400,-1026⟩,⟨-592,407⟩⟩ ⟨⟨-563,-129⟩,⟨1026,1221⟩,⟨-1099,-596⟩⟩ ⟨⟨-619,1423⟩,⟨696,179⟩,⟨-369,-921⟩⟩ ⟨-256,270⟩ ⟨854,-426⟩ ⟨1113,-540⟩ (by decide +kernel))
  case hb => exact cpCert ⟨-1742332263,0⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma cut47 : Reject ⟨29,29⟩ ⟨0,-4758586568⟩ (3*(picked vs1 22).t) (picked vs1 22).w := by
  apply rejectLarge _ _ _ ⟨0,4758586568⟩ ⟨0,4758586568⟩ _ ⟨⟨925283318,-429172385⟩,⟨-1324988265,-567558789⟩,⟨-1423754618,-1988835550⟩⟩ 193858
  case ho => exact fixLost ((⟨1,-1⟩:G)^6*(⟨5,2⟩:G)^6*(⟨5,-2⟩:G)^6) ((⟨1,-1⟩:G)^6*(⟨5,2⟩:G)^6*(⟨5,-2⟩:G)^6) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^6) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,2⟩:G)^6) (by decide) (by decide) (by decide) ⟨5,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨14892,-3253⟩ (by decide))) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,-2⟩:G)^6) (by decide) (by decide) (by decide) ⟨5,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨3307,20157⟩ (by decide)))
  case cut => exact (rule _ _ _ ⟨⟨-197,-515⟩,⟨-405,-206⟩,⟨-471,-678⟩⟩ ⟨⟨-783,-1163⟩,⟨710,1015⟩,⟨340,652⟩⟩ ⟨⟨-101,657⟩,⟨-1545,668⟩,⟨1509,-189⟩⟩ ⟨423,139⟩ ⟨-860,163⟩ ⟨-439,-19⟩ (by decide +kernel))
  case hb => exact cpCert ⟨-2056171967,3036098712⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma cut49 : Reject ⟨29,29⟩ ⟨0,-4758586568⟩ (3*(picked vs1 24).t) (picked vs1 24).w := by
  apply rejectLarge _ _ _ ⟨0,4758586568⟩ ⟨0,4758586568⟩ _ ⟨⟨-1820032561,-620763674⟩,⟨-402497499,-547761761⟩,⟨2187518038,-657527640⟩⟩ 207368
  case ho => exact fixLost ((⟨1,-1⟩:G)^6*(⟨5,2⟩:G)^6*(⟨5,-2⟩:G)^6) ((⟨1,-1⟩:G)^6*(⟨5,2⟩:G)^6*(⟨5,-2⟩:G)^6) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^6) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,2⟩:G)^6) (by decide) (by decide) (by decide) ⟨5,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨14892,-3253⟩ (by decide))) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,-2⟩:G)^6) (by decide) (by decide) (by decide) ⟨5,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨3307,20157⟩ (by decide)))
  case cut => exact (rule _ _ _ ⟨⟨1225,-481⟩,⟨-111,-854⟩,⟨-326,80⟩⟩ ⟨⟨326,658⟩,⟨759,547⟩,⟨910,693⟩⟩ ⟨⟨432,158⟩,⟨-2151,467⟩,⟨174,-688⟩⟩ ⟨191,759⟩ ⟨-235,-474⟩ ⟨-249,-76⟩ (by decide +kernel))
  case hb => exact cpCert ⟨-376880711,154051576⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma deny0 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨29,29⟩:G) ⟨1,0⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (1 : Cb (⟨29,29⟩:G) ⟨1,0⟩) ⟨29,29⟩ ⟨0,-4758586568⟩ := by
  apply noExit φ S _ _ _ vs0 [0, 2, 3, 5, 6, 8, 11, 13, 14, 16, 17, 19, 20, 22, 24] inject0 pre0 loc0
  intro i hi
  simp at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · obtain rfl : i = 0 := by omega
    exact cut0
  · obtain rfl : i = 2 := by omega
    exact cut2
  · obtain rfl : i = 3 := by omega
    exact cut3
  · obtain rfl : i = 5 := by omega
    exact cut5
  · obtain rfl : i = 6 := by omega
    exact cut6
  · obtain rfl : i = 8 := by omega
    exact cut8
  · obtain rfl : i = 11 := by omega
    exact cut11
  · obtain rfl : i = 13 := by omega
    exact cut13
  · obtain rfl : i = 14 := by omega
    exact cut14
  · obtain rfl : i = 16 := by omega
    exact cut16
  · obtain rfl : i = 17 := by omega
    exact cut17
  · obtain rfl : i = 19 := by omega
    exact cut19
  · obtain rfl : i = 20 := by omega
    exact cut20
  · obtain rfl : i = 22 := by omega
    exact cut22
  · obtain rfl : i = 24 := by omega
    exact cut24
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma deny1 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨29,29⟩:G) ⟨1,0⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (obj ⟨29,29⟩ ⟨1,0⟩ ⟨2,2⟩ ⟨0,-4758586568⟩) ⟨29,29⟩ ⟨0,-4758586568⟩ := by
  apply noExit φ S _ _ _ vs1 [0, 2, 3, 5, 6, 8, 11, 13, 14, 16, 17, 19, 20, 22, 24] inject1 pre1 loc1
  intro i hi
  simp at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · obtain rfl : i = 0 := by omega
    exact cut25
  · obtain rfl : i = 2 := by omega
    exact cut27
  · obtain rfl : i = 3 := by omega
    exact cut28
  · obtain rfl : i = 5 := by omega
    exact cut30
  · obtain rfl : i = 6 := by omega
    exact cut31
  · obtain rfl : i = 8 := by omega
    exact cut33
  · obtain rfl : i = 11 := by omega
    exact cut36
  · obtain rfl : i = 13 := by omega
    exact cut38
  · obtain rfl : i = 14 := by omega
    exact cut39
  · obtain rfl : i = 16 := by omega
    exact cut41
  · obtain rfl : i = 17 := by omega
    exact cut42
  · obtain rfl : i = 19 := by omega
    exact cut44
  · obtain rfl : i = 20 := by omega
    exact cut45
  · obtain rfl : i = 22 := by omega
    exact cut47
  · obtain rfl : i = 24 := by omega
    exact cut49
end F21

set_option maxRecDepth 18000 in
set_option maxHeartbeats 12000000 in
def L21 : Deck := (2966396418320278128241174832175694445441743947388874177618635900502297248453426186031564238887806938231681908254950671858881587422405237813466769533882246610383635685023571389988569472119116726783427369643524334730829603932849946573508968448 + ((223023933109105139732619924464411161749946487870460734401675006900879311941613707277941818102100545849147069876936895820153189860438707095400046923146658501211951378888807163222579947783185372456380166739605210847868527434436134553256100 + ((1055104213483351403313719633476386111128556676719517547507258730606934337092738550639103160741426594241758313262570463276261523058747429688978984506918204789149462586959046924826908198419439064500288469972492618113690294788288620116970731552 + ((190571161318911515415326469558658104054230251022265916069301497723408040392009260011749910109892098457250525351156301238483298572143369706597616205034245541890210395180866122563040036026625720527563440791227967427873076547673014831847362845 + ((833506800175778929002445622167959117134304548698543649305244897145939121973999419173130263893436249531402469314697114908256612710504441286967405412113300921083251389735187273195632268978438511095123244720193362907809836610691945125487181824 + ((1511078925237638763066472846231984784401452138492481058870021988204768453348293584480150751586616092801193505548966133226875289197090221201907137633083156565547904070402247687563083205550579761064224515885110614493806741770767349716065927736 + ((38092912707670507359191511994713914938327497352465474783533040775502830494943200898982328965222775230476201910059542508903816510615595308486768117122682154302051146163294407500976198703365493141189660134127019553087739609864455943096370599 + ((6046143965129955756478744591551795830831629036652558929187433000444636152402960994683966827068560817610319903608156707623108539418371424203391839555321618586509050742134719202902594856405762551511753350474080917715554655133562527572614414848 + ((2509888089576184940034033105832284234016415457440572129586587760504710685415458919045926577790611825498740534210323643291043378930667499870027108166084795564082160641879581642340200640715865442753506845461248403624422033142301294669398975890 + ((49735209892604032245135399159065616052943854526080578306097933846212462387183036008937941410511897468782021655477964407380920540575958566618738785789128856128612413412903635236444337412183031781965298686038196602814844987298628646207524 + ((1273870058510997500385966964958880346628440785638237035471267796844042870392360538336413375777466953677744257846716187575162480071547599237534391260677629116472858242021772550410929976628924041374520748355044683703222867789396579575117919106 + ((165440366803888747177787125020255551377089590089088450695778439211078596103035490447685830720107950086237946859792933052065789997391474961215561537040045321449334048064863617743840407231980823967979506083925940705821403283215535225115250241 + ((3384473179273848701441217032051843625833654032253500775569990006724300659153481675121475545370861184471435038161980990315869678708968763294529624555672973694641672073737550114078442861250429922620014621560394186169404132025368972262555263232 + ((3806371802142611767719599370726441994742282806701033555813931477256445126622378786476329676364277105681216092558676474233536410611757351632091271711531882082195376270016586742114768795197179838186858205690362710628277924892658091636869046032 + ((566046595532058195428815905367658422692228251372406650734796518466206586958478759071316522223796663717273165402155754510014859324997910385133418826333821974521744799445407389389300480092905848360136850769439361481598916688873640504066097 + ((1549989549612724732422583519345912782156166212764783106970957301116756633496055520339604839975869981916085665885440840629384405778153270435755044854671255583342459088855130747843357377773416313506131684660238891181475059054707259539500267551 + ((3078448765972401314132547908545388036723219249962283386594564203010692226299018514567668537181155945746073280564896433047121439441035422706198917530919115042711235427336872034872279572360576758470553225251667495167296000441768453033440327950 + ((859548881540736400250547056500598243958377721538326361248331535129416591922596823983512220078915218679699010195842456856160134757434707809287853649091738891168732168115618692884307207377651341661387705632395967499446781660888713743067910144 + ((1096362964529448046364638533432987037706312668954419655975925578729242637123826987316722498137026549870989026463613078349994481344782641873256581724831347531369888553588814161471493606106101444209575731450857013615599482318426448834807911240 + ((6061408913812778202024335185949447598594771591377843415051622043458451043310969996178866260662217553067549774231863500204545121898847942842326828899124503700194853747000566434566221330054031864931947131647373020246472434689866253333431354 + ((5212743909077626086443198261017217098793465156750513242509943564357885968351359081698291054875597626063251082489956518399034906994767771072237253436694629588107986967694572979686611748315287299561618135779464643811027662342690864401205920272 + ((5660232564641631740749155373864538365551517545633757495288808366446561253817581362525769998619505901876666747179878993580939958823387141562554261663181087613721637868392081308677684538771396183033473274701187513775617958297716025508719616081 + ((416919476508083349785974697930296031512955343268444427784512194026827717377928935292361145271623011274605457426422242986675032091468712178311800503850315647582756398279545553156700550366871749695873319211902168537040793558517799495707721730 + ((1394337116166589752595909643783166318795025341852521849729410013912603081801420747583338048212810347915229338047603228509142254487201648568156444503865311186302626740898090725400897367284150534458281476226485680954296904256604500147429524610 + ((285420206990603381055595292486765035362201569367689618682063875282976645452123198716894344101332318626310930754029594328068208775362336347321481466346942991397728644774766924323624920989546522150429105920065743486305691966215998343657638928 + ((3384473522686697348690494219583236714492887573695361485707439023059475797128057205208306697809672501879487115688746494669414844983530456577164502993544226636769711469477394995693768280929064988136912807327755866403829514432459820998446293248 + ((1821876700844483922308493608739990796470655999411712416016180166893021352021110208482499158424522246926373120230756253425984472118558849235239654127734858320403749487686596991668691137437054654503220442621227364464927113903610506399017292088 + ((1700790189589051313870779760911837518581356919569848318380253714925772566135606434091332036711877076422011936830881908707279720856140762407931825762658059154436279420809599883357329579704619615170665687176574501717055327130914564885971573 + ((2513738730010612849131551571121691830676556743195523066278292816541826913902944033842170546882212209576028788193718705127466654131571471301571821998467040018072128689743151351273415838628299785316506850663493838823237335105654782416293103649 + ((16279916040569465554073647668843912153226272359624259834118711913094024722073558461631438126304037931507712897062609113172218056260972099844096923298668840383615536134229025785450028006858352765484028034674057213184774188393056560529327409 + ((781409458357431948992822729916497420734249726180456420159769849392926038843574112265410876577734268600837082441084815843220548641349385026815508316675233883433443824668321322253139067145450121778857280401218462892792562183715599034160914768 + ((965619603348833867257374363693896756779569407465986348882412191288993900776735001681397580711687428677065882790520053221507383085561747211743845402454258990464175168344224891178878591689669194341522319017664451375791167439949559359564960264 + ((8935254486644579936509153161351007063017967560716270184953913708939173901303900619666895168569323768149410011314340430749468223062622232149724559630639881800436514923102444761012843818274582908184046607645346001139912466249659819583603524 + ((5212845640517253728659231086229411545659005035125808301149690334126296118584400473789227150548380514606151325359656331486601380549422771780772308922055558410959900859583148042341181911257427658301258509153125073266083453911845387595580998112 + ((6542779036585724172218374006725545877796897650012209493751203529560886275885636386917303712753488681099222289939673320527728797812869803854398876992696933866602068673399353453256576037797144860419283797601179758002246782266085897473306133360 + ((833520535073046552295820633987148352116341685108669364903726115944497961735414001646269999119088079217114839286673120417275939982804291799925432221055426321540935437798264321135345789934455324632822434001586995464289384438311773476447191041 + ((5548823863397758852155917799130303922172382612588400155496532015634917759193205517700841993360317405771041067589933506975144878368486643404752811889605032203403163303720205653362586293309616847385504287288759503608392134938794729489079537282 + ((619970740921577627706247838970012631525718644898556801359013474320006480705574462253503111115108485323160701312767781624354164245500925724528743855493920953904832521722483102122252069463460936701979085714451487172292556574610997081578464368 + ((3389357274671574266820439108951273079442649027268678940039432116782584650057593314605315422619771397875133352009852136976388483668967956560025756914181824931606627426723282959838017614345397709582068737984360393086157611098597243351126777344 + ((521418787259616810899976804724297740005659900779409169502842959703519824375195005022674892713942224813260638825308672898028820666665020136236231838821662460744856324377507856302070341621176594408578030720311487268154670281054542876930692137 + ((990989451865523897848927181376616591817850944548168672606804459882252197962269011347816070825939305167457927718131774268796268458074828492866612845140838707652010254256060584660030336774177636942868659537457809162235379094985113183715384 + ((507711670364228519244895131376177672994446087436426249525082453619275616152490857842893059088850812086116562291902511702930188587678185558993339823607025663909263131071315129381728696402221156569366361707528450852175686730120372462556686370 + ((472259969076953893554529299041434258004292685555478892132329640460533080877149286768210971259441407051587816965629693797657728452378622258921061457295986301761628203495714575612650451468056246482471319892592141751628219991402688045260027156 + ((2500507644906597535406586399500801950557649508594802552002612225333649297570074482588933833809848639462674667617850983011668205955568263758449980815229120272615145158503409345764869008065718049007062150695018812672941537180306585952226508800 + ((4835311390512539491890770088821697660279431152926143104553741015956307567001354345684261632375284611694334169199820774739069649276449316021784079754657941233346041045612898336584268575661753679578179696193392992189417297190763707694760600 + ((4859163644899761054350358295961588329285449166517005325137964328072902634964273983367507172216877803981963952737018352181647213309874145363215840375709334874878735249146631210039676491218675187363832634852094098720551099513127350750150683 + ((2288874101243419853295307789655021533784830045518448618740407355953241010783110689743164741721485256631435694669685781527216231002897191720972659200344526470974682085589473344364253530748859271117161739809841829739869487876866393272323376640 + ((6016972513184817928351520875168527276728560785463362077656522695021294564371356668735949336063105285468966370077076156898458101170699008114595002913568619307489098182483232330958271787491597020661751198019516511371456848118958343434308706532 + ((71795815404838521594582230134990259247337078887225668397612601771963929017900859250958515561252985131885296970598519130124000571796604638162888736023880723852371670708586509343275669701419809456942936091754817514856610229051228038365202 + ((1793155713860604923386330034408433604935609112169944926225785537547054078642141806085429212530595365013700946263491768757061793010907888457364816070194214503356779464200154996849864931400536808133288149158547292869361841452755821927248759422 + ((14147883891769742093369345542285352829350611334177558805670464727266057537752834548100947267268458269441218059567059961880886025888661958508775586202361704473610468790912519365490696394919665905592080972116043735741521338227437618266690081 + ((3281913577745291116538409195573484076799589668186421357845851451637558246461576409681428643551139800433723711728705272249176908999991416175240715032288819311162113347395955573223941600745794881427344416406851977698836074387109328814656217088 + ((5038978064471910353458166120108337212539755352011734586497668062350720923571906431960447353712526577253932429574992436801977395545814738388471324293771703789408291046004883692125529628197840903628749727662325439126088098029954616849755934546 + ((137588947487888981918814205740627527215792456028184487149032040120390925054776771391702506351675379520199577428829279748545390781695067008840432496722734484370212754082767819295689537896968460705949799316472251966773623500533173462237337 + ((1679823582836220584367713402832372397310189556289168206733469300363352908550341148282281091442175162795684829918268415971645740397478175122628204787146050739100975918961161926421661847744097975726930575504072451569310039029568137493118982112 + ((3607883219285354065371995730038423971847767069741836814875568090171564540562198602607565958081854654198807981429428263482640400541352617797661122957857812836671060809249491115494904962538560209614016207349250809641538517964063714523704070461 + ((5834525605021150624093477529649088407195463436806828414278253968031888670892479303010252357446694779622889404239628268099529576037691582835703249853078023117571593365162378714162088605234072789147347789786093838650813362243045238932091305985 + ((2448566552992201162011521703286900944315530812024819548954756627835909585060773091670968746924259901340846796118883560850194545624618341883024356661062983346139429882717661628370483552327753293707072353473948007589172272632839860815453860103 + ((49774679745861702429413799630776812833030693857863094873839945477262821706342502618533630477827136493628696943435488539380221529808090226291617576363598075499560032610084432524690861620894272177421292239707801475959081615116155657352380461 + ((1455372291645588058524786206438250064088768989306795286904818836009484030226658930428483457200089580018102797963706037883911390623765334492411666425888572014467766565093387765774126638293319446011365772541741324203249203288503319563430952448 + ((444446231938095455110834515882251247657905291994916115124357133756606050727852613604231721611470609583333799264255748161097572592584908134117983193903362527812984341874921065598576873834448747550013672774033859561570808562677022997318292388 + ((87888069480433398537045353702359947936065429825381727236953080799965275406870720765748370561263462206664921793049393222043194500522766245677773260648044172245118235202775086187217985226400063931364066139563965184248238470249260741820420 + ((6372582709803625330965382109718620540220075191835264074022729703880496645048891164038390896530970580265770423623617193499027335366381101656102045902746386825551323096500912250756299856729131613520180386797474289845272886371243952668359022974 + ((17297210311750129574120426814395214867923717722251519564886088761013998821665051931817057085618373343968990211572551129810136413842319166926770988020103543332741069013570528905362604851422259055794212614954290576654676990684857381712635604 + ((3491916805272410856776458672648751648665455163951501422229955815831590512572193278912634643289336473333077627108239757110404880358664180211573194595912694107336491343805927344293675701770111812878819413680939935881953992106960025770274611456 + ((40866997396921754217605631950169229804327610883901885253315464349618589270216745486825764319375775264234977086072961235149259814554316500018455894416737062067686231489551656054449230337015592005788561475358983970553739184997927673051026196 + ((42554748474703458992392610385598753021755550406873119902775810194097135101546529306502010773528893723017523298006088666842154705931825442275142372314764089310286778064706618840348362254929542801580096126882428102921783984825143554736173 + ((1237852434060749360286790066750762341172893746579097329942612265406680854100918794969939959279055909792825473879428535103483787940605678967858312845218585548279684083683701908211305389775832894371373093590636826416045627272435427340030466144 + ((21474840705739294621183644538111034893547799829976781043840534672498829087970125338426704744314567315790718474057445108861936508796137975699014621724730382742153490648598067592489858265684018668509873430990761068713477233001312007833527040 + ((5808466700651825802755063299391378422566084316035174511662864979261467919176413722828307134134395599230202623662889385897205192651743359228226712261016815246902175520716441052084564404332329110707106964284933866047396761337638367654578081792 + ((1409131197662949107902214317315505704051731195622565907058871397231551397642744218157181944004886693942461689589405856503453686124133627270710275477333454878879566370775706616956668995745447767690424750142585874321629636455959369423716020711 + ((21678821930243154947841276552879560361810137708882072902674545786197330609523413982210875925121323804673025243570794510751981545140939419966661494426046302876471181328162535764533194282848291111291970632944145653773535886179810273124158562 + ((4385753834252540654903560638130625298013666695873110838002306536019156256709522388420670804318076132739940858300007851169851834240030886296924745893973659369112516844639403689532985844111809638423930878630302305826261388213940224470233417248 + ((288577998601523689826316428916731601046021272623070348747085389756775325670027328451916596195821687630143963809936423676921385907534719723430532106056452569379213740740031406526748396531167743477163131838670351434229342502932708301869876177 + ((5834576720717978701488565834490079041672726545838933338764266193721286101964027509034931292161801812284582685050988071718430713893731017334027521957619077621639061956684307927982640200132573118913205427503222747875051894319812470229652602887 + ((5532569967711507444724874898047550436221684666970682871695782931507020573077584679740622440829900296555208005002154078037408948525653322772040376424369761522712661416748121840109799824559672602282044424348751769048779976164527804379584022397 + ((468970833149746780645801269370783048436340566334555582522536209416673171760611537697699186004183054700635422700829617828866156860558883698415831942250857211989350486474897522276726072027185333340003749571224382372605420742941538828259690369 + ((3280285874031965913751153679631444515775094522186111037638191627286532166121157442585490307738665230104417026459503397848547982049460693291148364871455580545282584245989601208672217243298094393533384685934514901286479236388029430123734785280 + ((2147717612935271237646863071693610014650302215811609605775790224837511414515063730220384511272664632678412085840949794589400517975254024084243485004896392615784023271091710253857807715360816714046589829483488710648018310286335627442268353599 + ((2274593229048567403395672988537713328441883209319577869408104393057931237867796385803943198403471475641188405124873700361880251282317061141314490278869269748819526299720221127271087842016105659130675715851433588254798710919532498186666332 + ((1523529277148596674226088347285869743570415178869228258667398984780514998825689597704934377952273640136368344694506009057247709339879478335586415387609287120626959049330207328803564320628887225824680874312903800376891329653786339801357662174 + ((40846788068738781574563429690563523218477591138741122084866333981308679281638938782968742998306548629148470871756829855236735368260251831261945042568450499871564956114338414997962809397526643116561356701889292910500081418379903885133035331 + ((2526564192631750719272266277835380034257320223784558950440148038137229511839988143020597328958948751746820823254865741789220726063912409017348332327124007623646288750287322508733548982408832474300808373022514900119229181461848239751865700353 + ((2141294209057913754724320251513667217339545534816643433255999626805245307188964700182436403346745604602932735972349121742355084750583388517793845273584184189273478804292738438132923375893983063456359614442895526199828170417535273205443335656 + ((47193422412050009289687285225452052492968766936318903224307308810231768492640680004545047931017391180169097987359443884124776040750853478365889187034318525756603700291702381301010453770789850001526307962526366917190517346258075724327952185 + ((621768764869385457980945093867016486340018157411609964975563591959441102885612064729875671359739934497535653468951453348726818968711374668558737646720373752527540655591365741195365625877635129543293212165297528930271227292003073799132382736 + ((1020854232037305520141943985614267213894926626713175076819199381542622052050222307594545121004838127458936684724114149271358905605276204134132135166527200985476658070812464445778330610426842123238644850065947600010447043519097890869123154534 + ((244533470649710747095639263852586026457579031922210815715610810525818488273278439849992) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800)) <<< 800),1343)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
lemma rows21n0 : Steps ⟨29,29⟩ ⟨1,0⟩ L21 3 163 :=
  checked [140189838111620,141285155437709,141285155502986,140189838177925,141289400009092,141289400007807,141289383496070,141289417046647,141289416852093,141289383297918,141289400139905,141289400139648,140194267297140,142384532851851,140185526170235,140185660392846,141289400140670,141289400140413,141289349745277,141289450406774,985714346982272,1267189306850176,985714346918782,1267189323629442,7178159556363630,7459634516231570,7178168112939661,7459643055964787,6897788319202435,8865909820976506,6614114352921725,9431058898709894,8867013627641728,9429963665276800,1267189307048569,985714296652423,9711438607771769,9148488772249735,7177064356674422,7460738272426890,985710052013442,12242514442552690,1267185011881342,12809862358271374,7742217544495731,13370621945540733,8021493481108109,13933571898962051,9991814089902972,10275488123554692,13371708438253460,13932459452632940,6896688858102393,6615213814020743,13090242102063215,12525093091700881,14776888626874499,14497612774475901,4927467776866963,5206743848221293,17311263012850807,17874208604259451,17875312528163957,17873113320484236,17592737989561481,19000108561434476,19282682999374716,17874208654591892,19843433996911492,11117709668487803,20407483411826813,20687863238588784,20970433297877123,9710339147007605,21533387696996230,9149588149470859,22096337633574778,7740009947822201,8023683981473927,18999008982895737,17875308116151431,8022588697577099,7741113788237429,8868113206510986,9428864119833974,17873113387598479,19001212368224881,8023683964564597,25472937691607946,25474045877058677,7740009981441163,26319561779737462,26318470857718923,18718637879949955,27161787719777646,18155687859157629,27726936629083538,27444357829593468,28007307715643780,13089142607152534,21253007819837316,20687858860003196,12526192620045674,28006212565962104,27445461669481864,7178163868173706,7459638794356086,21533387697057917,22096337616793731,8302959884530303,14777996812381305,13933563258957437,32231635818549124,8586633918182017,14496521835670663,13370613288693379,33353137662037884,23222237490146174,23503712517385090,8585542962742150,8304068036559738,5207847520599910,28851741403418241,29696166249336447,21251908324920204,9147389143383181,9712538069531763,20688958388341620,24066662453971091,23785187460417645,7740009964599937,8023683981408895,8021489303521690,38140406860452220,38138216544570212,7742213265852774,38984831874797956,38987039487527836,6615213814215293,6896688807768707,76093805018398755467,73788243484162034570,164869041248473675654,166021682381910541943,8097894889993044075,164869043447614573685,166021682373437846924,166021682373505351054,164869043447681289853,39206509320483800223,36900947786247610244,74946794488286308481,74946513013275912319,81864321312575557482,79558200139804797583,3465661207007162230,4618300132830312047,73787962004973974406,76094087592971241075,74941167183497035915] (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
lemma rows21n1 : Steps ⟨29,29⟩ ⟨1,0⟩ L21 163 323 :=
  checked [74940881310456971381,76093806113666009227,73788244579428764552,4618301240865029010,3465659003621577339,422764360007550,421664814888838,47709456640604546,47990935878989190,48274609929484156,47993130590307975,48274614257544072,49117943921021059,423863821369983,49117939760335477,422764393626751,47710560497598079,422764393692807,50807888997480079,50805690074953857,47427990354753137,48837559849025155,51932689376444033,51933784609945721,51933780230705554,49962364572827012,53057489788307597,48836456076046975,47992035424107392,49963459755997560,53340059948119165,54464864621139067,51932685148255869,55030009353631102,55028909942599297,52777114390331776,55874434233106573,55872235293609358,55591859828783486,56717759618192509,56436284759381123,53340059964834935,57563288388859254,47992035457596545,50242735726297221,53622634419354508,58689175460812148,422764393495934,422764376914820,50805685746694520,48554985394505604,60096554588933265,422764393496701,50242735726166922,60938780512721278,55311480035449218,61502830027633010,54467059467059325,62064680453244280,57844754792154504,62628730002176651,62628729851121795,62627638929358979,62629833674680951,53621535008588684,61221359228844695,52496734613440633,64316480216733552,51090459174662510,50243839549476226,51369735194900095,47710560480818817,66006438178550915,58125130273817205,55594063147144084,62628738558492540,67133437663608208,67133433452597112,62065788537700228,47710560514574196,68259328997683070,51369735144441740,58969563827438205,51932685098060664,63755737994009484,48836464682693502,69665608681423228,70228562828823406,70229658045480834,70510029232901233,48272410905905542,58406609562660997,68539713052706184,49681984829756294,72197779648121483,61783209737687930,47429085537727876,51088260201280892,64036104851784345,64317579845337703,73886629441138301,67412709272223371,74168117319534958,49963459722575477,53904113758277486,58405510033869445,68539704412043897,56154814060461956,60376938711187842,62911308734759559,76702478686720137,56436289037109881,56999239007373959,77548011768542588,75012533676765317,74451782746599547,72761829180209295,78675002663997814,72198879176259697,79235757771615373,70227454811275907,79798712019947394,58969559532795266,64881637833146507,51932685131874945,71633734528429673,71919607484280471,79518328032165228,81769032628988284,81769028317974916,58686980799692180,82613457677019524,82613453197578620,63755737876037247,55590764629229185,56999234695888264,56436284675095928,84020836721063304,84585981403043477,84302311781987704,51088260234966914,47429085504042878,74733257757004672,75294008619799424,80080182802678650,47992035440821126,78671708474474880,79236857400623488,47992031145655925,80080178558041739,61221355101519764,55310380573753196,66287908927271808,50525310180946816,84019728670031226,84303402653154694,60658413654149743,56998135234594927,56437384186529937,74733257773510532] (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
lemma rows21n2 : Steps ⟨29,29⟩ ⟨1,0⟩ L21 323 483 :=
  checked [90776236112115833,75294008686833532,81488652919601809,81204978902792815,70508929754433149,92183611130155141,52213060563011709,55874434334033288,84864157861447032,67412705027259250,49963455511296910,56155909293702273,77828387250208644,94435410859754350,79518328049074578,52776010533210759,60376938677634161,71074087253931894,77829478222624903,77545808483879537,96404627578126461,56153705908435065,77266532530424463,55310384852335227,61221359295888005,97814201468421247,87960378360626026,98374952449050747,87681102407170966,56999234762603143,56436284775496313,56999238973883764,56436289020462476,82051607134564218,100345285959384695,100347485016266367,82893833024597894,101191909879086729,101189710838929025,66286809448810621,102034131407037055,50526409793112195,102599280518455937,63754634119775881,55591859845695095,97814201501579891,56999234745893772,97530527585827469,56436284758786932,56718854935316079,57279605932852881,101190806073079172,100346381025047932,53901910490513519,98657522726108564,60376934432868234,62909109711564409,72199982915945842,72760733913482638,61221359379709834,55310384868786038,97250156331756673,96405731418467455,50524210786961260,66289008388114324,82333077799471227,109353575984959362,109352485046290300,83175303723190405,110198000999305086,110199109151262596,109915426477016193,110762050480931967,56998135133728640,56437384237248384,48273506139342190,58968459987480709,91058806372593787,98657526970549650,113013858900867468,47990940207384946,80081286609340814,53901914751995284,113295333827513708,114420134239894916,61783209805052284,49681984762378628,92465086089621884,58125130290597778,79235762150929792,78672812146980224,51368635633077875,47711659959094925,48554989655786613,80081282297721469,102598185184167824,102035235264431984,82333082161474440,83175308034665336,72479258953549421,53622634452977299,54747439159997318,102879660144164991,119769253929971311,57561080775141240,63192779450509192,61784309366747522,49680885317661054,63754634153658493,121455909095378796,55591859761678467,84583782480251250,85146732399987086,53620439842516846,72481462170644370,54748534359948413,102878556337696652,57843663904013688,62347263531384200,109916530434407272,110760955314011032,109916526022266481,110760950952398479,71917408478397834,125678029568636021,71635933400630646,56436289104079487,105412930740185980,56999239040658049,105694405666368388,127370173601381473,327498248116546470282,195997078543195605633,227125960267176111747,28915502696898857075,418590586355121681282,420864341216990364275,225973037667335370620,250252506208476821380,30044498832813686138,27738654719793334148,73915471273096481427,76221312083303762541,217960008030319908236,276763508364896341141,209832982127264689283,498130630798410477693,532697727163787282061,4739898422264168565,3586695442681001344,229511459599565156993,250264046682505118841,318254327306947494258,226020606938416576900,227125959171892147839,260628799749854560118,544179934789233568132,543027295863410033769,378206245546486822272,214523480039659307125] (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
lemma rows21n3 : Steps ⟨29,29⟩ ⟨1,0⟩ L21 483 643 :=
  checked [303218778475977405573,199523960005725422964,531503710312614234514,530350507333047519598,254851243278413629075,236412663082835284870,209879705873886841459,194923814461343232906,213343254362783115140,532777384586491626599,86469534510362036847,84231809549318647690,536115677806018597011,534963037776388199312,544186128338266196328,543033488308636444809,195997078547557611904,327498247017102016633,532700823388547671416,213337907437754480741,226020606938399802485,250264046682488337796,226020606942677990533,250264045582959936892,254796074183011892092,236417448157472914555,541891546527144444055,28950968543998018960,30104171523581317253,540727363824429131387,540727645299388999301,539573878270373954920,401280437133512906893,212193149811278450072,303321235371812100243,199557735903435592600,570696567549061139854,469287045509922326677,237581910127484769672,223735312701997351051,533803079393068878720,498123311349453718890,76221031703593847949,198357809177162836613,73914908323210169740,223735311606780888954,533803078297852017287,27798329609567634047,526987444306946526106,246828082741242862219,26645126629984075650,561479669428080578665,562632310561517431184,215676401544282735761,250252506212721524610,225973036567807165055,195997078547540902264,327498247017085171841,401280437137824846989,212193148711783402900,257165250165775238757,216804833626404513158,237570368558239608192,469239475143658471533,336701070281111857799,340191924046083884906,193759352482640857229,208679215098165628296,318206758040161323643,229499918025991879562,194923814461342903939,209879705873887167342,498142170177255667841,327498247017118926216,195997078547574261893,532650156793262011774,213359018065335975541,193812551253272717967,525733192910285925246,208727347319216705386,229499920220703256697,403522948277211332749,197218117000756170112,635328289846641790828,306677541890252768367,304439816929209905028,212185547779310907515,401296764889792019312,27798328514384720009,26645125534800775536,224899772481559170189,289431289696004050316,197218115897016942737,403522949381084778880,240961017231469153923,372462184597207221134,522321432522797707152,215676401548527374447,525739102793891874674,525738821318881478542,195997078551818833272,652622111311937825409,453166691023560085137,449639808461569102222,533803078297852087437,223735311606780824972,195997078547523925890,327498247017068593783,213359016961529315955,532650157897068671874,260628800845071222417,227125960267108815238,260628799754183083392,227125958072414077061,4739615847826354301,3586976922002816368,260628799754199989120,227125958072430723195,11657145974861566872,10504505945231562899,167174039832941721195,168395079385719401334,412746320314082879372,416273202876073872487,220288087558331530604,463522437986837949565,568470383053456379798,569591215306911487631,44964362543505116568,46185399888669350029,299828130906520905859,298607092457550218088,563847155465783567491,564931958922220503908,303266347751336742547,199535499380258673550,342486227672207617928,341265189223237060719,239876212671243383672,325124285963978963059,86597043774306816358,84291482240069559953,215676400444704199042,522321433626587333265,227125960275715518585,296380907961995588486,195997077448012365961,327498247021363497344,327498247017118728058,195997078547574454911,227173528438694774672,260640341323444949127,592602075032784366470,242182055680473728619,539635802765216813424,251405426609226803845,249031468863262328170,704239336718977,704239370206845,180567848966714489] (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
lemma rows21n4 : Steps ⟨29,29⟩ ⟨1,0⟩ L21 643 803 :=
  checked [180284179311852910,703139892134272,181129699391471996,181692649395225464,704239353562243,181410074889980037,704239387113599,182819648847251834,704239336782465,181410074940572568,181129699425092215,183662965541603451,183100024312200564,182538169491622272,184788882662066303,183664069398529420,185071448577113719,180848228743480453,185914769650118000,180848224448379007,186476624554850172,183943349646759045,187040673851801450,704239319940476,704239370143357,183100015739236236,185350724648072827,704239353430394,181693748839545993,182818553563416950,180849323959879046,189575048255076738,189572844969822871,189571753998060697,186477728260720008,190419473167775361,190981319398882961,190982418876631402,181412273913233800,191825744312106894,191544273580359560,192389802299982483,192388702737891969,192388702704339822,184789973583757943,193514602779081849,190982423037896819,191261694813701484,194357919523635074,194359014757007718,188446949274316421,187322148912923002,195486018436955247,195484918874994813,191545373041524082,185350724547217035,196610823127598452,196609727977847921,189010998773057651,194359019052371824,197734519716158067,193796077638225523,198298569147182199,705338915586944,196047877502436224,199142994161402768,199142994128111733,185350724530832521,192952747958368130,199989622392781712,200550377534552723,196329348167075953,704235025173629,199707052115593341,201395897731222386,193796077688682107,194078647848569999,202522892888342386,202522897250356600,186759194613676398,192388698476939381,187322144634007406,181692649395485558,204209539396758914,185070357722395787,184227019452286067,198019293193930369,205336551633354140,186196248955423622,183098928994686079,204492122424834444,206462455935833227,189573944414736009,190139093424706683,180285274478052728,198298569281927550,185069249620709007,193794969570609010,184507403406898315,203084751920140411,183664073660071543,200831852561329799,209559775963286402,183100020017298830,210122725832950389,206463546890946928,210684567701717374,210682368644840563,210682372956716155,201957743861263485,183100024278908792,190981327938224765,183381503516968330,210121626354740349,207306872309255030,213218941986703734,213217846753591917,191262802898354566,193796077688947590,214344850449660814,186196253317497469,185914774012331918,210964947394460807,215468542793843070,205618026710594942,216033696099174529,192106119626524293,180566749454825083,193233123356410742,204493217658341005,198299673037736332,217721446347212176,217721450675474290,217721454920109677,206180972402732932,209277201357376109,211529001221587063,219410300619752573,219411391390519182,219411400114998411,213217842508759952,220537295692725124,220535092357855100,220536191853039492,220535096736515209,190137998124220800,221945770054744683,191262794308221306,199708147382584939,222789091194602860,222787991716462195,205899501653756300,219973246227808646,201678467908010876,224195366499681150,192107223516547211,224757221303875221,181412273930268287,185915873473494914,209841246594560396] (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
lemma rows21n5 : Steps ⟨29,29⟩ ⟨1,0⟩ L21 803 963 :=
  checked [704239370271106,204492122475234437,226447166464230541,226448274549411463,199425572978323073,189572849197748108,212654896883854208,187041773480936326,204492122458456958,190417274111036294,227291591293698412,228978250754386302,217722545942594701,229544490619208586,186478823477510514,213781900513476723,189012098368309120,201395897697864819,200832947794903926,231233340412367507,183382594505841010,181692649412064128,201677372708187779,186759198925685620,232638516407206776,702044608237966,227010124940406660,233485136065293953,210403097053530743,219973246227872128,234330673341620863,234327374823650174,234890324709964684,234892523699338881,234893619067131264,234892528078523294,233765515741331826,236297699677343638,236297699693920369,236298799138178438,235735849134623084,192107223550491012,230386725048843144,204493222053972605,189572849181224322,227010120662353031,213780792395008117,185071444298860418,236017324195277953,239676498842257521,239676490269233781,239677598454487159,221099146134975105,240803489721319814,240802390142653577,240801299237728656,225884216444030830,241930489156561035,229543395385575314,199707047837466998,242772715029557887,242773823080723854,210964951790161816,243617148599694722,193794973898996086,224476841509679480,196892298121088394,236299894438924421,245023419593425033,245023415348924778,183381499255354244,186759203237363076,204492122508723588,194641597768431731,222789091161378192,246994839713642366,181692653673412994,180848224498580099,210964947461703279,248119640058855810,235172899231595898,248682594290530700,248682590012210052,248684789102315884,227010120662286210,227573070632554382,212373417578231421,218565871294189197,195203448210025864,219973246177541247,251216972954562175,251215873493268587,224477945367003510,252060293977378676,252343963782842475,252342872895097210,219973246211228026,194640498256742517,180848224481739644,197174872609157763,219411391490918505,201676273263538295,254594672608376710,213779697161569411,202803272581477248,193232023912156012,235172890625216641,236581373627101556,192670177731378313,197173777376049765,181692645133942413,248965168762025083,257409418180791407,214625225948759699,197455243728950413,220817666879685781,231513720290047107,184224824707480946,248965168845718141,259378639127018093,259380846656713076,250652919077103496,181691549900243326,252623243981194126,248966263995531911,261067488971035010,261070791784036465,231513720306236045,260786022550564234,211809372424930684,224475746310124163,185350724530442116,194639403107250044,219973246177544060,256000943751722619,263882247294125958,198018193749672330,233765520069659534,196047873224045693,212936376105209208,704239370403459,198300768204190584,204210647531809917,205618022381875588,232919991266206343,266696997111305078,259379738672588678,267261042382237321,242209769303935627,267823988024246419,267824000791448689,195766398197074065,196047868929344398,183100024295425924,704239370404736,258254942605839246,215750017669757559,262193388961626512,270357262680559470,199144102229739131] (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
lemma rows21n6 : Steps ⟨29,29⟩ ⟨1,0⟩ L21 963 1123 :=
  checked [199707047870957942,219691771251164048,192107227811581312,187040669556896877,218565871344250497,228136024880941197,246995939208956029,793290075352313332094,2353833945143346534,2353835044671422081,27905290105079496825,227126241746464379005,929323272421859492220,260754056106001596312,900432117862324206721,812889740930579464323,260764752163656335236,525926001074520486021,1128711420203671453821,737997976455924973177,522548020978577733249,214678571652265111940,1120719782660674717574,418786492938862102922,1126484390183641907578,523661535990773742211,76367117220751442806,1019310822476273059720,255070231909822794116,250457701466482247819,1129869689728574387074,214716853344398242694,737949843131150988419,530535154917702789753,1120719782660674650486,208898765580050269068,6038342489830421388,739091225261224588927,523661535986445420426,7192108419350824051,1151769004767105286524,1152922490316865497219,1125251811260642591096,226248320194491550347,529191674853896192882,1148316715277277628270,527159424422516852871,1128711420195098364019,1148311085782038121611,227400115799258597511,527159425522028349326,1155268302777117401986,318207039510809579145,229704551433538537870,1137951680734901071242,892429784274440456076,27943851077343998854,1169062828435719490695,538415046890700639371,837089552053345220739,260758841189128368773,227398989899335107954,76368524595685199756,535175551383788162187,562830186370667024264,193967362490513919623,1172522155899443177866,167353903442470988162,837089552053328378497,168602807914136044137,250457701470726752136,1124098889756035807875,740223597997331613309,174366571012307258475,524579988835485449849,962757996055474633088,749399400758810539908,538641352772026337642,928181890291786090607,227400397274168199815,1095367894458265659019,1149514954253067641477,202035561222914343023,1196860171235773942885,1155274776701581628308,565151510503549534060,246998373998396339070,1128758145045527298956,553403025351128478863,193967363589958307977,1128710575774463198070,1135680177672795882091,213564213319096571274,372671884554452239204,463749024239350549647,220427981725630435212,84440101027756215399,742549988675550147456,1141392712325155356787,741328951326091080068,240012166180210968725,529417980735188208749,1153051406959988806249,744916910655181853335,1121793046746855667586,75214195716178087029,75213069816254663309,1202577209487727094658,1133414304110258187395,1204883052496957697932,3733343905479820403,26792055472627223179,570916118026634037395,918878861935983490442,1138002064755681883269,524799257842326336900,1129931614223467443839,567448346313508414348,236553400562617453193,812878200456601433474,566333425030285845370,498289099011258353518,737997693877242392195,1131144208423153795950,1139154986260255244405,1019251149781210464383,168600274639345714281,37169755289460773525,39379616435422598546,250459108841349087853,2306265773590415236,1189815415518676553353,260764752167917489022,57920936096994988950,166293868680212090252,748293485575331013516,266325571803518241642,267750961085581257355,1147158164273153279079,802513447389168046217,1133369831064005018994,548984433365747733902,1158734668214753593955,787513928454762499725,606641203545659969936,1120719781561146311815,748326136672596103052,2353835044654776437,1134481376846513407635,822039929469228127110,822033455544730226568,885512255246748972675,1140239790820598645106,1226777020614737758580,962769536529486415734,858926943696444230538,448761043584244804229,837089552053328313473,452219528822128672873,802486144316460604045] (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
lemma rows21n7 : Steps ⟨29,29⟩ ⟨1,0⟩ L21 1123 1283 :=
  checked [749446970034203234184,1123014085195792876679,1290119587518933335655,962769536529503323255,1131096075102591157365,1133322261792940848261,570945109949235106664,491421673628983517566,786361006950105248391,878594726219107961742,198513464839334094979,210107700605005948804,195092699447352591463,918946978884709549173,1158686533794763142532,584735694958213631633,743702910180140222860,743698125105553046376,742528876952785284243,737938301557594425722,1133323105118325803412,1118381850404570827640,303438328957795078028,421090928573225858440,841701239171233910413,900432117862307689860,1253305755690462121876,1148357810623860541585,604335360536462986090,1121840616017869440374,469513631770974782826,1127557654269822728576,303493780627752248447,1136860682625659009155,793290076451825025906,214641981004871340426,260834557957914134663,77518912825518417029,524783776718657782387,193939776843251018628,1156380691885010612098,551097184540937907339,75216447516008415849,418745680166750677374,587057017991567872364,353068279425923055460,227126240642624156036,1170283866884690636680,246906330585778591893,1146072515287963365505,1131096076197790911635,589347379872801057678,555906747467992958051,201965755428690300559,210104885855322672018,1245155647739788231787,215870619278247102322,341537936276629448062,744915785854803535226,78673241704924873060,2306265773573634181,1195580023037382135694,822088624644527713154,1134538515167307465323,1181813081930758783597,1152921927371207045512,167447916084658793858,793278534882596646529,227398708428653299833,1119566861160295726464,812889740930630057330,259681636457501527946,876288883209961302147,1121840614918374584961,1209483196941828451961,1133414305209786591877,938478527518661900654,227399552849255034242,593959066990740082578,751705242668512611212,76303785350991473293,74063807486328081770,401421175725657921159,551097183441460106630,4886546885096999822,255015626863819129196,214647891979382131337,912159491300536903293,584531907074991357543,74061274207259487875,929382945116905505644,547638418931884258190,953466508173700530279,208955623529607365275,1331672329856349014938,1131084535723762878085,1380115581822648223895,208679496573159181963,928229742137388797852,1119555320682022860160,962769536529452926579,817501426948973294209,1214026768214915186542,51001718215249399654,793278534878301746307,469239756614373577871,580193533258950346337,378432832902721931122,214663373103067918983,755243666799782226573,74061555686480971921,782882256617721599852,863586198985918811275,1141393275275142269848,216749947109769176968,37166661259445169542,378432832907067359608,525952180446461718149,551316451348738772619,215823331482075695468,749399399659349247107,255071357809679492735,198577078188382388851,790904574928968909162,29096773681428857449,991581032566839347052,74061837157212851054,525952180446444948364,1336304563548109967762,581292411568028553108,958157850511042254485,260834557953568763525,4887109835050290799,1143716851207905646739,641228848688193771661,817474123876349873560,203188482723226347906,1121793046746855606152,760996732744981507199,4886264310591877508,73980772368198625915,201959843354650829704,76366554270797757290,1120719782660657677182,809398888269430547585,71755431206635537770,1149531279806062232432,369139373601028334472,1219838945009013385100,1010039318218350365795,26791773997684192126,229706520658897233029,226246631348943096718,29097336631382280592,743762583974714508644,214716854448188253821,1125251810161147870080,1129931613123922397815,977725426842552263297,2306264674062138505] (by decide +kernel)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
lemma rows21n8 : Steps ⟨29,29⟩ ⟨1,0⟩ L21 1283 1344 :=
  checked [1218638453133830810502,1118381851504065611146,779422930249164296086,523646336337736266365,839327278122456221546,344724234116784154257,214637195930200214382,26793744326765737097,274669616013128983942,1125299380531689914995,739091224161763362957,862465365628741196684,554775216962104551812,737949843131218169481,743762864350213006467,2306265773523438458,57920373142780339839,1124098889756019033733,982369202112131142538,746008753189337204335,1021556992790407055218,542093080411429047443,167446790184785577621,1212953503029222336649,1482657477688815675017,4886545781323953289,870535816160988993428,1357036602957733270679,365749288977196619112,1131084535728091006854,421090365627550564973,255015625768619315084,962757996055474832501,1134475183293269574289,606437415666900363660,8345874348887990919,975419583833271538070,76367398700039761543,1135707762220580499336,208679496573176081794,2385923191982880132,1118381851504065610869,1126484390183708689531,1136787782805697301655,522548302449242631293,894667510334961576842,1339695212217044669587,1125251811260693117059,195118032199534741354,563983108974802210668,825539789338221503615,74062681586370775657,741456459494886116973,550148049824252924015,86742566332971049607,1131016981737941985409,255015626863869454728,525936698223247978878,165142353451010785385,737938302661417733763,3735314230317060237] (by decide +kernel)
lemma steps21 : Steps ⟨29,29⟩ ⟨1,0⟩ L21 3 (L21.2+1) := rows21n0 |>.trans rows21n1 |>.trans rows21n2 |>.trans rows21n3 |>.trans rows21n4 |>.trans rows21n5 |>.trans rows21n6 |>.trans rows21n7 |>.trans rows21n8
set_option maxRecDepth 30000 in
set_option maxHeartbeats 200000000 in
lemma rank21 : matrixOK ⟨29,29⟩ ⟨1,0⟩ L21 (227253467336358724474, 170) (1019417784062656152687, 1) := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
def idx21 : List ℕ := [0,1,2,0,650,713,168,991,0,189,0,488,0,836,0,1159,0,0,892,0,0,0,0,0,0,243,16360759580,0,982,749,0,988,16763232427,0,32,1017,8423280865,511,0,704,714,735,353,13911703713,109,610,126,0,0,0,0,16344207530,16310342087,0,0,7987900565,0,17150206442,17937564162,8944435292,0,0,0,9832968562,0,0,0,0,0,970,976,16445673698,640,7249252418,0,146,1006,648,348,1061,13307392153,222,262,19548488245,1186,0,850,381,901,0,0,0,0,0,0,0,0,973,0,24,987,0,144,0,730,209,478,816,0,0,1045,115,670,58,12283916587,137,1170,895,0,397,0,441,0,0,0,0,0,0,0,3289100314,0,0,0,0,0,18055463140,0,9161453834,0,0,0,0,0,0,835,4,186,0,0,645,178,282,40,535,864,0,19833786687,1190,373,383,22049100402,0,0,0,16293495238,23,3,768,643,720,0,482,30,1038,0,786,230,0,1121,1157,0,2768670824,614,0,0,14834360517,0,0,0,0,0,17485521396,0,18692690178,14532583730,15572336950,12955168842,0,22384734842,0,0,978,0,328,0,886,644,214,0,0,174,480,17217622049,759,1054,840,237,1100,4816232508,754,20120789070,0,0,1312,1318,1337,0,0,0,0,0,0,0,16427524552,981,7600967705,205,459,463,0,10,653,814,1066,0,529,260,838,753,568,0,1231,15472152669,0,433,0,0,0,0,0,0,0,14129066247,0,0,18139537931,0,0,22166639222,0,0,983,985,986,0,185,663,175,16981209264,1014,1024,0,0,294,0,253,1132,570,0,934,0,0,0,0,0,984,0,221,0,169,661,863,17585217837,0,232,247,1103,550,19128992298,789,0,865,906,0,0,0,6090833984,0,0,16931701208,0,0,0,0,17721061582,0,0,20338946388,0,0,0,0,0,0,181,709,0,276,465,151,200,486,0,17653936164,62,17971126664,1125,733,0,1229,877,604,1315,0,0,0,0,641,989,990,0,16697401350,97,12,191,0,0,516,0,697,297,0,790,81,21226762836,891,421,0,0,0,0,0,0,0,12501893125,13374291976,0,17317163500,18929315896,19045085465,0,20505088576,13861359975,1980190836,0,0,0,0,0,457,182,199,646,0,15052591287,1053,207,218,712,758,1205,0,1243,0,439,445,0,679,0,992,458,462,1000,467,0,177,0,504,662,518,0,669,1102,722,67,1189,0,888,0,428,0,0,0,0,0,0,0,0,0,0,0,0,20270137918,0,0,10722492867,0,0,0,143,996,0,99,649,73,0,494,224,830,0,1141,746,14415130718,0,132,0,0,0,7736180801,993,0,16865214471,466,1010,17115431396,235,498,357,8607908043,0,0,1122,293,1223,873,21329043557,1307,940,0,0,0,0,0,0,8322552031,18591994400,0,0,21715014027,0,0,0,0,145,0,16814870701,1003,464,75,0,1016,28,195,0,212,48,18325188842,540,1104,275,1178,0,580,20807184968,1262,909,0,0,0,0,240,997,0,194,0,1015,703,680,1058,857,1112,1123,0,1168,0,338,0,89,1269,0,0,0,0,0,0,16746422622,0,0,0,0,8843747370,0,0,20471525723,0,0,0,0,323,426,16914555351,27,0,508,69,241,1142,302,316,364,1250,0,0,417,134,0,0,0,871,0,468,150,17368653838,805,17518096890,44,213,521,0,289,0,743,1188,870,0,1295,1341,0,0,0,0,16964976859,17100153315,11025309709,0,0,0,18090250256,0,0,0,0,0,0,0,0,0,0,0,0,0,7887212691,1007,0,479,202,239,1027,0,1072,1086,0,0,157,331,0,0,0,0,0,7954337940,477,774,0,179,0,0,1059,0,1101,542,18795065613,0,159,624,142,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1013,0,9,0,0,1040,38,0,519,0,538,272,1137,1156,321,0,14163423599,612,415,15891898535,0,0,0,34,481,485,0,493,8305500348,1037,37,0,0,77,0,748,1204,807,0,590,602,917,622,0,0,0,0,0,0,0,17267966132,17501499897,0,0,19481375279,0,0,0,0,0,0,0,0,675,29,17301529067,507,0,660,792,0,1109,393,0,1187,20035178825,594,618,632,636,0,0,0,0,0,447,1023,0,11,497,251,18258063405,706,0,358,5789548564,887,0,15623397787,1324,0,0,0,0,11595780127,0,0,0,0,18409095413,18560127231,0,0,13492170888,0,0,0,487,17132732905,1033,402,360,46,0,1074,0,827,49,15354028187,548,1145,9447874630,755,0,1232,588,21094105251,1291,0,0,0,0,0,0,0,0,184,1036,503,1057,215,677,249,0,552,13978427410,0,778,1228,592,21394596440,15455584662,1342,0,0,0,0,0,0,0,8591143113,0,18357031156,0,0,0,0,0,0,0,721,1039,0,204,71,0,1084,18340249842,0,52,0,741,326,0,1268,21881287276,423,0,0,0,0,17467851251,0,685,0,250,667,0,1095,270,1158,1166,1213,0,903,924,0,0,8406175936,0,17569628358,15068749859,0,0,13408170027,18979660054,0,19800228158,0,0,0,0,0,656,1049,14850535831,280,0,211,520,11662942544,248,54,0,0,908,123,0,0,17551802877,510,1050,708,1062,1067,14800949263,0,308,314,1206,808,0,0,598,900,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1060,0,61,517,0,537,0,47,343,53,87,0,22468645312,0,0,208,1065,515,216,8810184745,1085,11562316030,51,19246453293,304,0,312,1184,0,85,1245,1266,387,0,945,0,0,0,0,0,0,0,0,17855312024,0,17955463557,0,18727940250,19229671980,0,0,0,0,0,0,0,17921589458,119,39,50,0,0,79,694,12032196885,0,20152664636,351,0,925,0,0,0,0,0,0,0,1073,0,1082,238,0,953,1118,547,0,303,1183,1196,355,0,0,1285,1292,2181566486,443,0,0,0,0,0,18290663657,0,0,0,0,0,21981974941,0,0,0,0,0,0,220,18038243555,229,18122195466,231,1098,541,0,324,798,809,832,0,98,0,404,138,0,0,0,0,1079,0,528,0,539,0,551,0,333,0,608,6729302137,1329,0,0,0,0,0,0,0,12585808140,0,0,20943073655,0,0,22284038581,0,0,0,8910872671,1083,534,291,683,0,390,307,763,322,13760671827,1237,1246,385,606,419,1317,0,0,0,18273137176,0,236,246,785,18575204895,1111,271,727,878,311,0,582,907,0,0,0,0,0,0,0,0,0,0,0,19348848657,0,20555440706,21042159995,0,15086387307,0,0,0,1099,681,0,711,0,1136,893,764,0,332,20538659393,1244,1290,1331,0,0,0,0,0,252,1110,710,0,1167,0,313,779,1209,377,111,943,1330,0,0,0,9414312004,0,20135866939,20590665810,0,0,0,18675900672,259,1124,274,288,19783438653,1218,581,846,902,15422022248,425,0,1335,0,0,0,0,0,1117,261,9144668424,853,549,872,12854276151,0,725,736,19465470510,361,0,831,376,0,391,435,966,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1126,19030003991,1138,856,300,1177,0,349,923,21025378682,430,957,0,0,0,0,57,1129,718,290,1172,325,794,354,1238,14247330166,388,0,0,0,0,0,0,4782665787,19112210985,0,0,0,0,0,0,0,1143,296,1151,1169,156,765,0,1195,1217,0,409,0,0,0,0,0,19196359211,0,1150,1154,63,742,320,0,802,84,0,1283,0,408,0,0,0,19281723690,0,20018385223,0,0,0,0,0,0,0,0,0,1155,737,0,1171,315,0,158,847,384,21480075370,110,0,0,0,0,738,140,19516662065,0,756,767,1203,20389290123,86,96,969,0,0,0,0,19531883060,0,0,0,0,0,5739204627,0,0,0,0,21782139495,0,744,19701256501,1175,0,330,1216,0,821,0,1287,910,0,0,0,0,1176,0,769,0,824,0,876,605,0,0,0,0,0,19817697846,0,0,0,0,0,0,0,0,0,0,0,0,1185,0,337,0,587,386,0,607,424,0,1343,0,0,0,0,0,770,20003319880,567,569,1202,791,20253356605,20454744410,0,591,597,0,904,0,0,429,0,0,0,0,0,0,20086034508,0,0,20842385774,14566174882,0,6695739512,0,0,0,0,0,13441827155,80,815,579,589,593,879,1281,912,403,0,434,1332,0,0,0,0,0,0,0,20301803854,20488307263,362,0,418,1319,0,0,0,0,0,0,0,0,0,0,0,20790387271,0,21377815127,0,0,0,0,352,0,823,20708135268,88,851,0,1272,1284,1288,1302,21966733724,941,955,960,0,0,0,0,0,0,0,0,0,1230,0,845,1260,0,956,1340,0,0,0,0,0,20741697696,0,21010198619,0,0,0,0,0,0,0,0,9816183152,372,1261,874,601,0,22267253172,0,0,0,0,1249,1255,880,0,911,1301,122,0,954,0,0,0,0,0,0,0,21127667802,0,21211574867,0,14817890404,0,21815701909,21864505963,0,2148003861,0,0,0,0,0,0,380,0,1267,1273,0,611,1322,0,0,0,0,0,0,0,0,382,0,1276,1296,617,422,442,135,0,0,0,0,0,2751885414,0,0,0,21916389786,0,0,0,1277,1278,0,1289,916,621,0,0,0,0,0,0,0,0,0,108,1282,1286,603,1913065584,15338115466,414,0,0,0,0,0,0,0,0,0,0,0,0,0,0,22451863998,0,0,0,0,0,609,613,0,416,623,1323,0,0,0,0,0,0,0,0,0,0,396,0,932,0,631,0,0,0,0,0,0,0,0,0,22252015782,0,0,0,1311,420,1316,0,635,968,0,0,0,0,0,0,0,0,0,0,935,939,427,0,0,0,0,0,0,0,0,22032319089,0,0,0,0,0,0,10538659964,125,942,22149792373,131,133,141,0,0,0,0,0,0,431,438,0,967,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,440,22367953529,444,10705707457,0,0,0,0,0,0,0,22418301565,963,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 200000000 in
lemma visited21 : visit ⟨29,29⟩ ⟨1,0⟩ L21 pool idx21 := by decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 10000000 in
lemma field21 (sq : Squarefree ((⟨29,29⟩:G)*⟨1,0⟩)) : Short ⟨29,29⟩ ⟨1,0⟩ := by
  apply checkedClass _ _ ⟨-1,-2⟩ L21 idx21 (227253467336358724474, 170) (1019417784062656152687, 1) sq (by unfold multiple;decide)
    (by decide) (by decide) rank21 steps21 visited21
  right; exact ⟨by decide,⟨⟨1,2⟩,⟨1,0⟩,⟨0,0⟩⟩,975,0,0,by decide +kernel⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma done21 : ¬ bad ⟨29,29⟩ := by
  have he : Squarefree (⟨29,29⟩:G) := (sfTwo ⟨1,-1⟩ ⟨0,29⟩ (by decide) (cp (by decide)) (by decide) (sfTwo ⟨5,2⟩ ⟨2,5⟩ (by decide) (cpCert ⟨-2,2⟩ (by decide)) (by decide) (sfPrime (by decide))))
  have hf : Squarefree (⟨1,0⟩:G) := (by exact IsUnit.squarefree (Zsqrtd.norm_eq_one_iff.mp (by decide)))
  have hp : IsCoprime (⟨29,29⟩:G) ⟨1,0⟩ := (cp (by decide))
  have hh := field21 (squarefree_mul_iff.mpr ⟨hp.isRelPrime,he,hf⟩)
  obtain ⟨K,_,_,φ,S⟩ := construct 11 (by decide) he hf hp
    (lower hh (mul_ne_zero he.ne_zero hf.ne_zero))
  apply splitCase (e:=⟨29,29⟩) (f:=⟨1,0⟩) _ ⟨1,0⟩ ⟨2,2⟩ (by decide) (by decide)
    (by unfold multiple;decide)
  · exact F21.deny0 φ S
  · right; right; exact F21.deny1 φ S

end Cb
end NT
