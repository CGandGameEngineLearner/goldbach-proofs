import Mathlib
import Conjectures.GaussianBeal.SeventeenTwice.STLocal
namespace ST.Cb
open NumberField
namespace F38
def vs0 : List (Rep ⟨1,0⟩ ⟨45,17⟩) := [⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨4798,-6075⟩,⟨-282,-454⟩,⟨111,1084⟩⟩,⟨-27,230⟩,⟨⟨4798,-6075⟩,⟨-282,-454⟩,⟨111,1084⟩⟩,⟨-41,61⟩⟩,⟨⟨⟨-4652,805⟩,⟨-196,77⟩,⟨-1118,28⟩⟩,⟨88,-75⟩,⟨⟨-4652,805⟩,⟨-196,77⟩,⟨-1118,28⟩⟩,⟨87,17⟩⟩,⟨⟨⟨1258,1723⟩,⟨-223,11⟩,⟨408,-373⟩⟩,⟨39,-14⟩,⟨⟨1258,1723⟩,⟨-223,11⟩,⟨408,-373⟩⟩,⟨-22,-10⟩⟩,⟨⟨⟨-182,-385⟩,⟨-13,-27⟩,⟨-42,-107⟩⟩,⟨23,-10⟩,⟨⟨-182,-385⟩,⟨-13,-27⟩,⟨-42,-107⟩⟩,⟨-9,-3⟩⟩,⟨⟨⟨1326,-1405⟩,⟨109,-102⟩,⟨287,-269⟩⟩,⟨20,-29⟩,⟨⟨1326,-1405⟩,⟨109,-102⟩,⟨287,-269⟩⟩,⟨-2,19⟩⟩,⟨⟨⟨-199,2428⟩,⟨-170,-68⟩,⟨581,-351⟩⟩,⟨-19,-16⟩,⟨⟨-199,2428⟩,⟨-170,-68⟩,⟨581,-351⟩⟩,⟨-7,9⟩⟩,⟨⟨⟨-196,91⟩,⟨3,-13⟩,⟨5,71⟩⟩,⟨30,-1⟩,⟨⟨-196,91⟩,⟨3,-13⟩,⟨5,71⟩⟩,⟨4,8⟩⟩,⟨⟨⟨-3441,-1860⟩,⟨85,286⟩,⟨818,-674⟩⟩,⟨-1,-26⟩,⟨⟨-3441,-1860⟩,⟨85,286⟩,⟨818,-674⟩⟩,⟨11,-9⟩⟩,⟨⟨⟨-5184,-7431⟩,⟨502,-252⟩,⟨-906,1740⟩⟩,⟨116,-45⟩,⟨⟨-5184,-7431⟩,⟨502,-252⟩,⟨-906,1740⟩⟩,⟨-42,-8⟩⟩,⟨⟨⟨172,217⟩,⟨-6,-31⟩,⟨-46,61⟩⟩,⟨6,-1⟩,⟨⟨172,217⟩,⟨-6,-31⟩,⟨-46,61⟩⟩,⟨1,1⟩⟩,⟨⟨⟨83,2088⟩,⟨84,-37⟩,⟨-414,-443⟩⟩,⟨-7,-62⟩,⟨⟨83,2088⟩,⟨84,-37⟩,⟨-414,-443⟩⟩,⟨-21,32⟩⟩,⟨⟨⟨373,-104⟩,⟨52,0⟩,⟨87,69⟩⟩,⟨21,-4⟩,⟨⟨373,-104⟩,⟨52,0⟩,⟨87,69⟩⟩,⟨0,-6⟩⟩,⟨⟨⟨1914,1207⟩,⟨73,-27⟩,⟨134,340⟩⟩,⟨34,-39⟩,⟨⟨1914,1207⟩,⟨73,-27⟩,⟨134,340⟩⟩,⟨0,-10⟩⟩,⟨⟨⟨-160,197⟩,⟨-24,-13⟩,⟨42,-38⟩⟩,⟨-2,15⟩,⟨⟨-160,197⟩,⟨-24,-13⟩,⟨42,-38⟩⟩,⟨-2,-3⟩⟩,⟨⟨⟨313,68⟩,⟨0,-3⟩,⟨22,-174⟩⟩,⟨-5,48⟩,⟨⟨313,68⟩,⟨0,-3⟩,⟨22,-174⟩⟩,⟨0,8⟩⟩,⟨⟨⟨15745,2258⟩,⟨-524,1122⟩,⟨-2196,-3867⟩⟩,⟨84,31⟩,⟨⟨15745,2258⟩,⟨-524,1122⟩,⟨-2196,-3867⟩⟩,⟨30,3⟩⟩,⟨⟨⟨2989,-1460⟩,⟨37,255⟩,⟨-847,-427⟩⟩,⟨-17,18⟩,⟨⟨2989,-1460⟩,⟨37,255⟩,⟨-847,-427⟩⟩,⟨4,4⟩⟩,⟨⟨⟨229,1488⟩,⟨69,182⟩,⟨-135,588⟩⟩,⟨41,-50⟩,⟨⟨229,1488⟩,⟨69,182⟩,⟨-135,588⟩⟩,⟨-6,31⟩⟩,⟨⟨⟨330,1251⟩,⟨39,27⟩,⟨204,280⟩⟩,⟨62,-27⟩,⟨⟨330,1251⟩,⟨39,27⟩,⟨204,280⟩⟩,⟨-39,-19⟩⟩,⟨⟨⟨3540,12237⟩,⟨-963,-1⟩,⟨2106,-2798⟩⟩,⟨4,-5⟩,⟨⟨3540,12237⟩,⟨-963,-1⟩,⟨2106,-2798⟩⟩,⟨-1,-1⟩⟩,⟨⟨⟨-1241,910⟩,⟨155,87⟩,⟨265,-398⟩⟩,⟨-70,-37⟩,⟨⟨-1241,910⟩,⟨155,87⟩,⟨265,-398⟩⟩,⟨-18,-63⟩⟩,⟨⟨⟨791,98⟩,⟨-33,60⟩,⟨-134,-210⟩⟩,⟨23,12⟩,⟨⟨791,98⟩,⟨-33,60⟩,⟨-134,-210⟩⟩,⟨2,10⟩⟩,⟨⟨⟨-107,424⟩,⟨-7,33⟩,⟨-24,205⟩⟩,⟨-40,-17⟩,⟨⟨-107,424⟩,⟨-7,33⟩,⟨-24,205⟩⟩,⟨3,5⟩⟩,⟨⟨⟨-5793,10754⟩,⟨260,786⟩,⟨-466,1460⟩⟩,⟨-65,-38⟩,⟨⟨-5793,10754⟩,⟨260,786⟩,⟨-466,1460⟩⟩,⟨-11,12⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre0 : ∀ i, prepared (1 : Cb (⟨1,0⟩:G) ⟨45,17⟩) ⟨45,17⟩ ⟨-60030900,250484732⟩ (picked vs0 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject0 : ∀ i j, Arrives (picked vs0 i).w (picked vs0 j) → i=j := by
  apply injectTags _ (⟨91,25,96⟩ : Place 101) (⟨19,20,127⟩ : Place 181) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc0 : ∀ i : Fin 25, (test left ⟨45,17⟩ ⟨-60030900,250484732⟩ (picked vs0 i).w && test right ⟨45,17⟩ ⟨-60030900,250484732⟩ (picked vs0 i).w) = true → i.val ∈ [0, 9, 13] := by decide +kernel
def vs1 : List (Rep ⟨1,0⟩ ⟨45,17⟩) := [⟨⟨⟨-13398,2419⟩,⟨859,297⟩,⟨533,-2788⟩⟩,⟨111,144⟩,⟨⟨1,0⟩,⟨-1,-1⟩,⟨0,0⟩⟩,⟨12,-89⟩⟩,⟨⟨⟨-101,-8826⟩,⟨669,201⟩,⟨-1983,1414⟩⟩,⟨-6,75⟩,⟨⟨0,-1⟩,⟨0,1⟩,⟨0,0⟩⟩,⟨-2,18⟩⟩,⟨⟨⟨-39565,34072⟩,⟨1733,-1697⟩,⟨2700,-5073⟩⟩,⟨-270,183⟩,⟨⟨1,1⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨-36,134⟩⟩,⟨⟨⟨67988,-35869⟩,⟨4605,-3199⟩,⟨15846,-10579⟩⟩,⟨-189,-300⟩,⟨⟨-1,1⟩,⟨0,-1⟩,⟨0,0⟩⟩,⟨-18,254⟩⟩,⟨⟨⟨-5419,6846⟩,⟨648,131⟩,⟨-604,-1660⟩⟩,⟨15,18⟩,⟨⟨0,1⟩,⟨-1,-1⟩,⟨0,0⟩⟩,⟨3,10⟩⟩,⟨⟨⟨138813,226604⟩,⟨-19381,5296⟩,⟨26915,-67937⟩⟩,⟨33,-12⟩,⟨⟨-1,0⟩,⟨-1,1⟩,⟨0,0⟩⟩,⟨-11,3⟩⟩,⟨⟨⟨-1860,-2095⟩,⟨-37,-415⟩,⟨-1122,-1571⟩⟩,⟨9,96⟩,⟨⟨-1,0⟩,⟨0,1⟩,⟨0,0⟩⟩,⟨18,-43⟩⟩,⟨⟨⟨225839,22254⟩,⟨-11145,-12900⟩,⟨-29301,57761⟩⟩,⟨33,-408⟩,⟨⟨0,1⟩,⟨0,-1⟩,⟨0,0⟩⟩,⟨-83,3⟩⟩,⟨⟨⟨-2250,-6007⟩,⟨233,-49⟩,⟨-48,1639⟩⟩,⟨-9,60⟩,⟨⟨-1,0⟩,⟨0,1⟩,⟨0,0⟩⟩,⟨15,-16⟩⟩,⟨⟨⟨500,291⟩,⟨-153,163⟩,⟨76,878⟩⟩,⟨-72,-75⟩,⟨⟨0,1⟩,⟨1,-1⟩,⟨0,0⟩⟩,⟨-3,-7⟩⟩,⟨⟨⟨-18369,5202⟩,⟨1053,839⟩,⟨-964,-1824⟩⟩,⟨303,-222⟩,⟨⟨0,0⟩,⟨-1,0⟩,⟨0,0⟩⟩,⟨-304,-51⟩⟩,⟨⟨⟨-2750,3349⟩,⟨674,192⟩,⟨842,3566⟩⟩,⟨138,15⟩,⟨⟨1,-1⟩,⟨-1,-1⟩,⟨0,0⟩⟩,⟨11,-39⟩⟩,⟨⟨⟨29403,85864⟩,⟨703,-4089⟩,⟨-15100,-7990⟩⟩,⟨291,180⟩,⟨⟨1,0⟩,⟨-1,-1⟩,⟨0,0⟩⟩,⟨-120,-5⟩⟩,⟨⟨⟨7884,7451⟩,⟨-40,-789⟩,⟨-2804,1117⟩⟩,⟨-12,-117⟩,⟨⟨-1,0⟩,⟨1,1⟩,⟨0,0⟩⟩,⟨-24,1⟩⟩,⟨⟨⟨-4819,11232⟩,⟨-713,-518⟩,⟨3283,-1049⟩⟩,⟨57,-48⟩,⟨⟨0,1⟩,⟨1,1⟩,⟨0,0⟩⟩,⟨14,-18⟩⟩,⟨⟨⟨1626,-1381⟩,⟨-55,27⟩,⟨-32,103⟩⟩,⟨-93,-18⟩,⟨⟨-1,0⟩,⟨1,1⟩,⟨0,0⟩⟩,⟨24,-17⟩⟩,⟨⟨⟨403,-1472⟩,⟨2,-119⟩,⟨72,-424⟩⟩,⟨-3,12⟩,⟨⟨1,-1⟩,⟨0,-1⟩,⟨0,0⟩⟩,⟨-4,3⟩⟩,⟨⟨⟨-5499,-3686⟩,⟨232,-11⟩,⟨-1182,1757⟩⟩,⟨-99,30⟩,⟨⟨1,0⟩,⟨0,-1⟩,⟨0,0⟩⟩,⟨-66,-37⟩⟩,⟨⟨⟨421,5978⟩,⟨219,-257⟩,⟨-1207,-791⟩⟩,⟨-33,-60⟩,⟨⟨-1,-1⟩,⟨-1,1⟩,⟨0,0⟩⟩,⟨31,18⟩⟩,⟨⟨⟨48986,21809⟩,⟨-2292,1086⟩,⟨3811,-15343⟩⟩,⟨-354,279⟩,⟨⟨-1,1⟩,⟨1,-1⟩,⟨0,0⟩⟩,⟨285,-44⟩⟩,⟨⟨⟨8094,-2421⟩,⟨-137,376⟩,⟨-1199,-2224⟩⟩,⟨-60,63⟩,⟨⟨0,0⟩,⟨1,-1⟩,⟨0,0⟩⟩,⟨-24,-26⟩⟩,⟨⟨⟨33018,-4445⟩,⟨153,-2481⟩,⟨-652,372⟩⟩,⟨-258,213⟩,⟨⟨1,0⟩,⟨-1,0⟩,⟨0,0⟩⟩,⟨-91,117⟩⟩,⟨⟨⟨19309,-10576⟩,⟨-669,2399⟩,⟨-1353,-4931⟩⟩,⟨219,-126⟩,⟨⟨-1,-1⟩,⟨0,1⟩,⟨0,0⟩⟩,⟨30,-32⟩⟩,⟨⟨⟨-2351,6136⟩,⟨-218,-625⟩,⟨3079,-375⟩⟩,⟨-57,78⟩,⟨⟨1,-1⟩,⟨1,0⟩,⟨0,0⟩⟩,⟨61,-6⟩⟩,⟨⟨⟨-6374,1713⟩,⟨-488,69⟩,⟨-1614,264⟩⟩,⟨150,-3⟩,⟨⟨0,-1⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨46,96⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre1 : ∀ i, prepared (obj ⟨1,0⟩ ⟨45,17⟩ ⟨0,1⟩ ⟨-60030900,250484732⟩) ⟨45,17⟩ ⟨-60030900,250484732⟩ (picked vs1 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject1 : ∀ i j, Arrives (picked vs1 i).w (picked vs1 j) → i=j := by
  apply injectTags _ (⟨91,25,96⟩ : Place 101) (⟨19,20,127⟩ : Place 181) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc1 : ∀ i : Fin 25, (test left ⟨45,17⟩ ⟨-60030900,250484732⟩ (picked vs1 i).w && test right ⟨45,17⟩ ⟨-60030900,250484732⟩ (picked vs1 i).w) = true → i.val ∈ [7, 11, 23] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut0 : Reject ⟨45,17⟩ ⟨-60030900,250484732⟩ (3*(picked vs0 ⟨0,by decide⟩).t) (picked vs0 ⟨0,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨-60030900,250484732⟩ ⟨-60030900,250484732⟩ ⟨1,0⟩ _ ⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩ 5757
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨3,2⟩:G)^5*(⟨8,5⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨3,2⟩:G)^5*(⟨8,5⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=13) (n:=7) (j:=163146144) (m:=(⟨3,2⟩:G)^5) (by decide) (by decide) (by decide) ⟨3,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-29,239⟩ (by decide))) (loses (oddOk (p:=89) (n:=7) (j:=787317761140416) (m:=(⟨8,5⟩:G)^5) (by decide) (by decide) (by decide) ⟨8,5⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨18882,-10312⟩ (by decide)))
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
lemma cut9 : Reject ⟨45,17⟩ ⟨-60030900,250484732⟩ (3*(picked vs0 ⟨9,by decide⟩).t) (picked vs0 ⟨9,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨-60030900,250484732⟩ ⟨-60030900,250484732⟩ ⟨116,-45⟩ _ ⟨⟨6684320636,12675386275⟩,⟨-607736018,-4725289920⟩,⟨6857442330,2576093480⟩⟩ 212929
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨3,2⟩:G)^5*(⟨8,5⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨3,2⟩:G)^5*(⟨8,5⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=13) (n:=7) (j:=163146144) (m:=(⟨3,2⟩:G)^5) (by decide) (by decide) (by decide) ⟨3,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-29,239⟩ (by decide))) (loses (oddOk (p:=89) (n:=7) (j:=787317761140416) (m:=(⟨8,5⟩:G)^5) (by decide) (by decide) (by decide) ⟨8,5⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨18882,-10312⟩ (by decide)))
  case boosted =>
    unfold boost
    refine ⟨cpCert ⟨3,-47⟩ (by decide +kernel),.inr ⟨divCert (by decide +kernel),
      cpCert ⟨-7638052,6468891⟩ (by decide +kernel),divCert (by decide +kernel),
      divCert (by decide +kernel),divCert (by decide +kernel)⟩⟩
  case cut => exact (rule _ _ _ ⟨⟨-444,-808⟩,⟨1062,2597⟩,⟨780,-551⟩⟩ ⟨⟨-488,342⟩,⟨-269,2113⟩,⟨-1442,1643⟩⟩ ⟨⟨2272,2238⟩,⟨427,1286⟩,⟨1014,-1692⟩⟩ ⟨-492,-875⟩ ⟨64,373⟩ ⟨1005,12⟩ (by decide +kernel))
  case hb => exact cpCert ⟨-15894023,86995432⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut13 : Reject ⟨45,17⟩ ⟨-60030900,250484732⟩ (3*(picked vs0 ⟨13,by decide⟩).t) (picked vs0 ⟨13,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨-60030900,250484732⟩ ⟨-60030900,250484732⟩ ⟨1,0⟩ _ ⟨⟨114279842,48950861⟩,⟨18004057,32746713⟩,⟨-42851904,-73286098⟩⟩ 140071
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨3,2⟩:G)^5*(⟨8,5⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨3,2⟩:G)^5*(⟨8,5⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=13) (n:=7) (j:=163146144) (m:=(⟨3,2⟩:G)^5) (by decide) (by decide) (by decide) ⟨3,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-29,239⟩ (by decide))) (loses (oddOk (p:=89) (n:=7) (j:=787317761140416) (m:=(⟨8,5⟩:G)^5) (by decide) (by decide) (by decide) ⟨8,5⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨18882,-10312⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨30,-44⟩,⟨374,372⟩,⟨114,-27⟩⟩ ⟨⟨-200,36⟩,⟨252,60⟩,⟨366,380⟩⟩ ⟨⟨27,-713⟩,⟨63,-136⟩,⟨516,-67⟩⟩ ⟨37,18⟩ ⟨-140,73⟩ ⟨-451,42⟩ (by decide +kernel))
  case hb => exact cpCert ⟨80740553,82522296⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut32 : Reject ⟨45,17⟩ ⟨-60030900,250484732⟩ (3*(picked vs1 ⟨7,by decide⟩).t) (picked vs1 ⟨7,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨-60030900,250484732⟩ ⟨-60030900,250484732⟩ ⟨11,-136⟩ _ ⟨⟨17825966923,-10665319864⟩,⟨5450150859,-6030206670⟩,⟨13463622674,-2205099776⟩⟩ 575717
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨3,2⟩:G)^5*(⟨8,5⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨3,2⟩:G)^5*(⟨8,5⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=13) (n:=7) (j:=163146144) (m:=(⟨3,2⟩:G)^5) (by decide) (by decide) (by decide) ⟨3,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-29,239⟩ (by decide))) (loses (oddOk (p:=89) (n:=7) (j:=787317761140416) (m:=(⟨8,5⟩:G)^5) (by decide) (by decide) (by decide) ⟨8,5⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨18882,-10312⟩ (by decide)))
  case boosted =>
    unfold boost
    refine ⟨cpCert ⟨-38,10⟩ (by decide +kernel),.inr ⟨divCert (by decide +kernel),
      cpCert ⟨1341106470,1153084454⟩ (by decide +kernel),divCert (by decide +kernel),
      divCert (by decide +kernel),divCert (by decide +kernel)⟩⟩
  case cut => exact (rule _ _ _ ⟨⟨-499,1687⟩,⟨-1597,-31⟩,⟨1963,1127⟩⟩ ⟨⟨-1067,2831⟩,⟨243,647⟩,⟨-467,-1990⟩⟩ ⟨⟨1461,1246⟩,⟨1683,-1328⟩,⟨1770,-986⟩⟩ ⟨1280,1249⟩ ⟨492,981⟩ ⟨1434,-1305⟩ (by decide +kernel))
  case hb => exact cpCert ⟨-60611467,-75402452⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut36 : Reject ⟨45,17⟩ ⟨-60030900,250484732⟩ (3*(picked vs1 ⟨11,by decide⟩).t) (picked vs1 ⟨11,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨-60030900,250484732⟩ ⟨-60030900,250484732⟩ ⟨46,5⟩ _ ⟨⟨-2039483910,-3125281809⟩,⟨-5154817942,-2890569272⟩,⟨1145449366,-4835646414⟩⟩ 289696
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨3,2⟩:G)^5*(⟨8,5⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨3,2⟩:G)^5*(⟨8,5⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=13) (n:=7) (j:=163146144) (m:=(⟨3,2⟩:G)^5) (by decide) (by decide) (by decide) ⟨3,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-29,239⟩ (by decide))) (loses (oddOk (p:=89) (n:=7) (j:=787317761140416) (m:=(⟨8,5⟩:G)^5) (by decide) (by decide) (by decide) ⟨8,5⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨18882,-10312⟩ (by decide)))
  case boosted =>
    unfold boost
    refine ⟨cpCert ⟨-20,-21⟩ (by decide +kernel),.inr ⟨divCert (by decide +kernel),
      cpCert ⟨-24553203,12985567⟩ (by decide +kernel),divCert (by decide +kernel),
      divCert (by decide +kernel),divCert (by decide +kernel)⟩⟩
  case cut => exact (rule _ _ _ ⟨⟨1404,660⟩,⟨-821,-529⟩,⟨202,205⟩⟩ ⟨⟨-592,842⟩,⟨-1352,1039⟩,⟨842,-565⟩⟩ ⟨⟨-1078,-322⟩,⟨-662,-1404⟩,⟨-2285,-1052⟩⟩ ⟨-197,-208⟩ ⟨-817,-781⟩ ⟨2021,-85⟩ (by decide +kernel))
  case hb => exact cpCert ⟨-54055423,-52572720⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut48 : Reject ⟨45,17⟩ ⟨-60030900,250484732⟩ (3*(picked vs1 ⟨23,by decide⟩).t) (picked vs1 ⟨23,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨-60030900,250484732⟩ ⟨-60030900,250484732⟩ ⟨-19,26⟩ _ ⟨⟨-423353901,1624435952⟩,⟨-776166728,3708747071⟩,⟨653647836,-4707730⟩⟩ 254975
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨3,2⟩:G)^5*(⟨8,5⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨3,2⟩:G)^5*(⟨8,5⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=13) (n:=7) (j:=163146144) (m:=(⟨3,2⟩:G)^5) (by decide) (by decide) (by decide) ⟨3,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-29,239⟩ (by decide))) (loses (oddOk (p:=89) (n:=7) (j:=787317761140416) (m:=(⟨8,5⟩:G)^5) (by decide) (by decide) (by decide) ⟨8,5⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨18882,-10312⟩ (by decide)))
  case boosted =>
    unfold boost
    refine ⟨cpCert ⟨21,2⟩ (by decide +kernel),.inr ⟨divCert (by decide +kernel),
      cpCert ⟨-35222167,9100865⟩ (by decide +kernel),divCert (by decide +kernel),
      divCert (by decide +kernel),divCert (by decide +kernel)⟩⟩
  case cut => exact (rule _ _ _ ⟨⟨-1102,-243⟩,⟨-213,1000⟩,⟨-1442,-29⟩⟩ ⟨⟨1053,-1212⟩,⟨-122,121⟩,⟨-973,230⟩⟩ ⟨⟨-179,725⟩,⟨421,2521⟩,⟨317,-186⟩⟩ ⟨583,-78⟩ ⟨-210,-94⟩ ⟨928,-884⟩ (by decide +kernel))
  case hb => exact cpCert ⟨-17726955,93790820⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny0 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨1,0⟩:G) ⟨45,17⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (1 : Cb (⟨1,0⟩:G) ⟨45,17⟩) ⟨45,17⟩ ⟨-60030900,250484732⟩ := by
  apply noExit φ S _ _ _ vs0 [0, 9, 13] inject0 pre0 loc0
  intro i hi
  simp at hi
  rcases hi with hi|hi|hi
  · obtain rfl : i = ⟨0,by decide⟩ := Fin.ext hi
    exact cut0
  · obtain rfl : i = ⟨9,by decide⟩ := Fin.ext hi
    exact cut9
  · obtain rfl : i = ⟨13,by decide⟩ := Fin.ext hi
    exact cut13
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny1 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨1,0⟩:G) ⟨45,17⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (obj ⟨1,0⟩ ⟨45,17⟩ ⟨0,1⟩ ⟨-60030900,250484732⟩) ⟨45,17⟩ ⟨-60030900,250484732⟩ := by
  apply noExit φ S _ _ _ vs1 [7, 11, 23] inject1 pre1 loc1
  intro i hi
  simp at hi
  rcases hi with hi|hi|hi
  · obtain rfl : i = ⟨7,by decide⟩ := Fin.ext hi
    exact cut32
  · obtain rfl : i = ⟨11,by decide⟩ := Fin.ext hi
    exact cut36
  · obtain rfl : i = ⟨23,by decide⟩ := Fin.ext hi
    exact cut48
end F38
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma done38 (clh : Squarefree ((⟨1,0⟩:G)*⟨45,17⟩) → Short ⟨1,0⟩ ⟨45,17⟩) : ¬ bad ⟨45,17⟩ := by
  have he : Squarefree (⟨1,0⟩:G) := (by exact IsUnit.squarefree (Zsqrtd.norm_eq_one_iff.mp (by decide)))
  have hf : Squarefree (⟨45,17⟩:G) := (sfTwo ⟨1,-1⟩ ⟨14,31⟩ (by decide) (cp (by decide)) (by decide) (sfTwo ⟨3,2⟩ ⟨8,5⟩ (by decide) (cp (by decide)) (by decide) (sfPrime (by decide))))
  have hp : IsCoprime (⟨1,0⟩:G) ⟨45,17⟩ := (cp (by decide))
  have hh := clh (squarefree_mul_iff.mpr ⟨hp.isRelPrime,he,hf⟩)
  obtain ⟨K,_,_,φ,S⟩ := construct (by decide) he hf hp
    (lower hh (mul_ne_zero he.ne_zero hf.ne_zero))
  apply splitCase (e:=⟨1,0⟩) (f:=⟨45,17⟩) _ ⟨1,0⟩ ⟨0,1⟩ (by decide) (by decide)
    (by unfold multiple;decide)
  · exact F38.deny0 φ S
  · right; right; exact F38.deny1 φ S
namespace F39
def vs0 : List (Rep ⟨1,0⟩ ⟨37,31⟩) := [⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-808,-455⟩,⟨21,69⟩,⟨224,-126⟩⟩,⟨-40,11⟩,⟨⟨-808,-455⟩,⟨21,69⟩,⟨224,-126⟩⟩,⟨-7,2⟩⟩,⟨⟨⟨-528,1597⟩,⟨-122,-109⟩,⟨481,-31⟩⟩,⟨-8,75⟩,⟨⟨-528,1597⟩,⟨-122,-109⟩,⟨481,-31⟩⟩,⟨-47,28⟩⟩,⟨⟨⟨1740,-219⟩,⟨4,76⟩,⟨-366,-414⟩⟩,⟨28,-77⟩,⟨⟨1740,-219⟩,⟨4,76⟩,⟨-366,-414⟩⟩,⟨-20,9⟩⟩,⟨⟨⟨1259,1954⟩,⟨149,87⟩,⟨453,373⟩⟩,⟨-3,-52⟩,⟨⟨1259,1954⟩,⟨149,87⟩,⟨453,373⟩⟩,⟨3,12⟩⟩,⟨⟨⟨-562,-1143⟩,⟨59,114⟩,⟨102,-235⟩⟩,⟨38,-53⟩,⟨⟨-562,-1143⟩,⟨59,114⟩,⟨102,-235⟩⟩,⟨27,6⟩⟩,⟨⟨⟨225,232⟩,⟨-39,17⟩,⟨-22,-154⟩⟩,⟨25,-8⟩,⟨⟨225,232⟩,⟨-39,17⟩,⟨-22,-154⟩⟩,⟨-20,-6⟩⟩,⟨⟨⟨-13277,-884⟩,⟨81,-984⟩,⟨2238,2677⟩⟩,⟨25,32⟩,⟨⟨-13277,-884⟩,⟨81,-984⟩,⟨2238,2677⟩⟩,⟨16,9⟩⟩,⟨⟨⟨-1488,-1301⟩,⟨-144,-37⟩,⟨-481,-252⟩⟩,⟨6,1⟩,⟨⟨-1488,-1301⟩,⟨-144,-37⟩,⟨-481,-252⟩⟩,⟨-1,-3⟩⟩,⟨⟨⟨-516,205⟩,⟨33,24⟩,⟨28,-111⟩⟩,⟨10,33⟩,⟨⟨-516,205⟩,⟨33,24⟩,⟨28,-111⟩⟩,⟨16,-26⟩⟩,⟨⟨⟨-828,1697⟩,⟨0,142⟩,⟨-119,509⟩⟩,⟨8,3⟩,⟨⟨-828,1697⟩,⟨0,142⟩,⟨-119,509⟩⟩,⟨-2,0⟩⟩,⟨⟨⟨-409,186⟩,⟨35,27⟩,⟨-8,-7⟩⟩,⟨38,27⟩,⟨⟨-409,186⟩,⟨35,27⟩,⟨-8,-7⟩⟩,⟨-15,26⟩⟩,⟨⟨⟨519,1336⟩,⟨-87,84⟩,⟨161,-559⟩⟩,⟨41,-26⟩,⟨⟨519,1336⟩,⟨-87,84⟩,⟨161,-559⟩⟩,⟨39,1⟩⟩,⟨⟨⟨-2037,510⟩,⟨-198,121⟩,⟨-666,-3⟩⟩,⟨17,-60⟩,⟨⟨-2037,510⟩,⟨-198,121⟩,⟨-666,-3⟩⟩,⟨-20,-6⟩⟩,⟨⟨⟨3696,-445⟩,⟨-251,-125⟩,⟨-175,1006⟩⟩,⟨1,-10⟩,⟨⟨3696,-445⟩,⟨-251,-125⟩,⟨-175,1006⟩⟩,⟨-5,2⟩⟩,⟨⟨⟨1343,376⟩,⟨-84,-84⟩,⟨-157,347⟩⟩,⟨15,-28⟩,⟨⟨1343,376⟩,⟨-84,-84⟩,⟨-157,347⟩⟩,⟨18,-8⟩⟩,⟨⟨⟨-960,3901⟩,⟨-195,65⟩,⟨521,-55⟩⟩,⟨-38,-35⟩,⟨⟨-960,3901⟩,⟨-195,65⟩,⟨521,-55⟩⟩,⟨-8,25⟩⟩,⟨⟨⟨537,-2060⟩,⟨-93,-139⟩,⟨-108,-404⟩⟩,⟨-59,-16⟩,⟨⟨537,-2060⟩,⟨-93,-139⟩,⟨-108,-404⟩⟩,⟨8,1⟩⟩,⟨⟨⟨1317,1292⟩,⟨33,28⟩,⟨140,488⟩⟩,⟨9,46⟩,⟨⟨1317,1292⟩,⟨33,28⟩,⟨140,488⟩⟩,⟨3,26⟩⟩,⟨⟨⟨-1836,10851⟩,⟨434,-1190⟩,⟨-2746,186⟩⟩,⟨-68,-243⟩,⟨⟨-1836,10851⟩,⟨434,-1190⟩,⟨-2746,186⟩⟩,⟨63,-54⟩⟩,⟨⟨⟨-3916,179⟩,⟨-242,139⟩,⟨-992,318⟩⟩,⟨-20,47⟩,⟨⟨-3916,179⟩,⟨-242,139⟩,⟨-992,318⟩⟩,⟨6,-15⟩⟩,⟨⟨⟨1246,-1071⟩,⟨47,-114⟩,⟨265,-335⟩⟩,⟨30,19⟩,⟨⟨1246,-1071⟩,⟨47,-114⟩,⟨265,-335⟩⟩,⟨-1,10⟩⟩,⟨⟨⟨1145,6958⟩,⟨-532,56⟩,⟨1178,-1537⟩⟩,⟨-32,-3⟩,⟨⟨1145,6958⟩,⟨-532,56⟩,⟨1178,-1537⟩⟩,⟨15,6⟩⟩,⟨⟨⟨2050,-407⟩,⟨74,203⟩,⟨-567,-668⟩⟩,⟨-54,-79⟩,⟨⟨2050,-407⟩,⟨74,203⟩,⟨-567,-668⟩⟩,⟨-16,47⟩⟩,⟨⟨⟨-43,-126⟩,⟨-11,-31⟩,⟨118,46⟩⟩,⟨1,46⟩,⟨⟨-43,-126⟩,⟨-11,-31⟩,⟨118,46⟩⟩,⟨-16,9⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre0 : ∀ i, prepared (1 : Cb (⟨1,0⟩:G) ⟨37,31⟩) ⟨37,31⟩ ⟨-246579988,-88714684⟩ (picked vs0 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject0 : ∀ i j, Arrives (picked vs0 i).w (picked vs0 j) → i=j := by
  apply injectTags _ (⟨50,1,1⟩ : Place 61) (⟨50,13,47⟩ : Place 61) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc0 : ∀ i : Fin 25, (test left ⟨37,31⟩ ⟨-246579988,-88714684⟩ (picked vs0 i).w && test right ⟨37,31⟩ ⟨-246579988,-88714684⟩ (picked vs0 i).w) = true → i.val ∈ [] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny0 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨1,0⟩:G) ⟨37,31⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (1 : Cb (⟨1,0⟩:G) ⟨37,31⟩) ⟨37,31⟩ ⟨-246579988,-88714684⟩ := by
  apply noExit φ S _ _ _ vs0 [] inject0 pre0 loc0
  intro i hi
  simp at hi
end F39
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma done39 (clh : Squarefree ((⟨1,0⟩:G)*⟨37,31⟩) → Short ⟨1,0⟩ ⟨37,31⟩) : ¬ bad ⟨37,31⟩ := by
  have he : Squarefree (⟨1,0⟩:G) := (by exact IsUnit.squarefree (Zsqrtd.norm_eq_one_iff.mp (by decide)))
  have hf : Squarefree (⟨37,31⟩:G) := (sfTwo ⟨1,-1⟩ ⟨3,34⟩ (by decide) (cp (by decide)) (by decide) (sfTwo ⟨2,1⟩ ⟨8,13⟩ (by decide) (cp (by decide)) (by decide) (sfPrime (by decide))))
  have hp : IsCoprime (⟨1,0⟩:G) ⟨37,31⟩ := (cp (by decide))
  have hh := clh (squarefree_mul_iff.mpr ⟨hp.isRelPrime,he,hf⟩)
  obtain ⟨K,_,_,φ,S⟩ := construct (by decide) he hf hp
    (lower hh (mul_ne_zero he.ne_zero hf.ne_zero))
  apply splitCase (e:=⟨1,0⟩) (f:=⟨37,31⟩) _ ⟨1,0⟩ ⟨1,2⟩ (by decide) (by decide)
    (by unfold multiple;decide)
  · exact F39.deny0 φ S
  · right;left;unfold multiple;decide
namespace F40
def vs0 : List (Rep ⟨1,0⟩ ⟨47,11⟩) := [⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-175,-1428⟩,⟨-4,-60⟩,⟨76,606⟩⟩,⟨25,12⟩,⟨⟨-175,-1428⟩,⟨-4,-60⟩,⟨76,606⟩⟩,⟨0,-3⟩⟩,⟨⟨⟨5921,-7354⟩,⟨391,622⟩,⟨-2724,-178⟩⟩,⟨-17,82⟩,⟨⟨5921,-7354⟩,⟨391,622⟩,⟨-2724,-178⟩⟩,⟨4,-44⟩⟩,⟨⟨⟨4750,1603⟩,⟨-128,-356⟩,⟨-969,989⟩⟩,⟨-2,-3⟩,⟨⟨4750,1603⟩,⟨-128,-356⟩,⟨-969,989⟩⟩,⟨-1,0⟩⟩,⟨⟨⟨-1050,539⟩,⟨108,-76⟩,⟨-260,164⟩⟩,⟨-82,25⟩,⟨⟨-1050,539⟩,⟨108,-76⟩,⟨-260,164⟩⟩,⟨13,23⟩⟩,⟨⟨⟨2493,15046⟩,⟨388,1186⟩,⟨1360,4094⟩⟩,⟨37,-122⟩,⟨⟨2493,15046⟩,⟨388,1186⟩,⟨1360,4094⟩⟩,⟨42,33⟩⟩,⟨⟨⟨1225,1102⟩,⟨-99,83⟩,⟨-5,-363⟩⟩,⟨-25,-28⟩,⟨⟨1225,1102⟩,⟨-99,83⟩,⟨-5,-363⟩⟩,⟨5,-16⟩⟩,⟨⟨⟨974,-111⟩,⟨75,-20⟩,⟨269,-63⟩⟩,⟨16,5⟩,⟨⟨974,-111⟩,⟨75,-20⟩,⟨269,-63⟩⟩,⟨-5,3⟩⟩,⟨⟨⟨16680,17937⟩,⟨282,-1802⟩,⟨-6311,2010⟩⟩,⟨41,-20⟩,⟨⟨16680,17937⟩,⟨282,-1802⟩,⟨-6311,2010⟩⟩,⟨-34,-1⟩⟩,⟨⟨⟨-2388,-185⟩,⟨-185,2⟩,⟨-637,-49⟩⟩,⟨-30,-29⟩,⟨⟨-2388,-185⟩,⟨-185,2⟩,⟨-637,-49⟩⟩,⟨-21,6⟩⟩,⟨⟨⟨65,-152⟩,⟨-37,-23⟩,⟨-66,-16⟩⟩,⟨1,-44⟩,⟨⟨65,-152⟩,⟨-37,-23⟩,⟨-66,-16⟩⟩,⟨7,-15⟩⟩,⟨⟨⟨745,2692⟩,⟨-298,-18⟩,⟨807,-578⟩⟩,⟨-24,55⟩,⟨⟨745,2692⟩,⟨-298,-18⟩,⟨807,-578⟩⟩,⟨-17,12⟩⟩,⟨⟨⟨29,-5974⟩,⟨-251,566⟩,⟨1195,-287⟩⟩,⟨-89,84⟩,⟨⟨29,-5974⟩,⟨-251,566⟩,⟨1195,-287⟩⟩,⟨-72,-13⟩⟩,⟨⟨⟨532,1699⟩,⟨76,-117⟩,⟨-498,-86⟩⟩,⟨6,-19⟩,⟨⟨532,1699⟩,⟨76,-117⟩,⟨-498,-86⟩⟩,⟨4,1⟩⟩,⟨⟨⟨-1059,-438⟩,⟨-57,4⟩,⟨-341,32⟩⟩,⟨31,14⟩,⟨⟨-1059,-438⟩,⟨-57,4⟩,⟨-341,32⟩⟩,⟨1,-3⟩⟩,⟨⟨⟨1888,1361⟩,⟨-33,-149⟩,⟨-543,423⟩⟩,⟨-6,49⟩,⟨⟨1888,1361⟩,⟨-33,-149⟩,⟨-543,423⟩⟩,⟨-6,-3⟩⟩,⟨⟨⟨69,124⟩,⟨3,-11⟩,⟨-44,3⟩⟩,⟨2,-7⟩,⟨⟨69,124⟩,⟨3,-11⟩,⟨-44,3⟩⟩,⟨-3,-1⟩⟩,⟨⟨⟨1720,-1337⟩,⟨52,169⟩,⟨-600,-148⟩⟩,⟨-2,-3⟩,⟨⟨1720,-1337⟩,⟨52,169⟩,⟨-600,-148⟩⟩,⟨1,2⟩⟩,⟨⟨⟨170,-1841⟩,⟨-8,-137⟩,⟨8,-494⟩⟩,⟨-14,-21⟩,⟨⟨170,-1841⟩,⟨-8,-137⟩,⟨8,-494⟩⟩,⟨5,-19⟩⟩,⟨⟨⟨749,454⟩,⟨32,3⟩,⟨-52,-507⟩⟩,⟨-93,28⟩,⟨⟨749,454⟩,⟨32,3⟩,⟨-52,-507⟩⟩,⟨47,3⟩⟩,⟨⟨⟨256,2101⟩,⟨-124,-73⟩,⟨653,-502⟩⟩,⟨-44,81⟩,⟨⟨256,2101⟩,⟨-124,-73⟩,⟨653,-502⟩⟩,⟨2,34⟩⟩,⟨⟨⟨-258,1935⟩,⟨113,-92⟩,⟨-484,-304⟩⟩,⟨50,11⟩,⟨⟨-258,1935⟩,⟨113,-92⟩,⟨-484,-304⟩⟩,⟨22,-5⟩⟩,⟨⟨⟨-5240,1253⟩,⟨-88,236⟩,⟨-1035,1278⟩⟩,⟨-35,-152⟩,⟨⟨-5240,1253⟩,⟨-88,236⟩,⟨-1035,1278⟩⟩,⟨55,-4⟩⟩,⟨⟨⟨-3622,-1595⟩,⟨211,-212⟩,⟨204,1067⟩⟩,⟨2,15⟩,⟨⟨-3622,-1595⟩,⟨211,-212⟩,⟨204,1067⟩⟩,⟨6,-5⟩⟩,⟨⟨⟨-11386,-13195⟩,⟨1190,-432⟩,⟨-1343,4498⟩⟩,⟨-51,-70⟩,⟨⟨-11386,-13195⟩,⟨1190,-432⟩,⟨-1343,4498⟩⟩,⟨-1,-51⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre0 : ∀ i, prepared (1 : Cb (⟨1,0⟩:G) ⟨47,11⟩) ⟨47,11⟩ ⟨107159812,239141716⟩ (picked vs0 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject0 : ∀ i j, Arrives (picked vs0 i).w (picked vs0 j) → i=j := by
  apply injectTags _ (⟨9,16,4⟩ : Place 41) (⟨10,54,16⟩ : Place 101) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc0 : ∀ i : Fin 25, (test left ⟨47,11⟩ ⟨107159812,239141716⟩ (picked vs0 i).w && test right ⟨47,11⟩ ⟨107159812,239141716⟩ (picked vs0 i).w) = true → i.val ∈ [0, 23] := by decide +kernel
def vs1 : List (Rep ⟨1,0⟩ ⟨47,11⟩) := [⟨⟨⟨-687,-8652⟩,⟨-320,95⟩,⟨1470,2509⟩⟩,⟨-15,-204⟩,⟨⟨0,0⟩,⟨-1,0⟩,⟨0,0⟩⟩,⟨-36,-32⟩⟩,⟨⟨⟨-4124,-9981⟩,⟨-181,652⟩,⟨2387,316⟩⟩,⟨-156,21⟩,⟨⟨1,1⟩,⟨-1,-1⟩,⟨0,0⟩⟩,⟨-57,-16⟩⟩,⟨⟨⟨548,-5315⟩,⟨-174,-146⟩,⟨495,-476⟩⟩,⟨57,0⟩,⟨⟨1,0⟩,⟨-1,0⟩,⟨0,0⟩⟩,⟨26,18⟩⟩,⟨⟨⟨2035,9498⟩,⟨-65,254⟩,⟨1742,750⟩⟩,⟨51,-144⟩,⟨⟨1,1⟩,⟨0,-1⟩,⟨0,0⟩⟩,⟨20,21⟩⟩,⟨⟨⟨16003,-14868⟩,⟨1180,-92⟩,⟨709,-2257⟩⟩,⟨-141,-240⟩,⟨⟨1,1⟩,⟨1,1⟩,⟨0,0⟩⟩,⟨51,-17⟩⟩,⟨⟨⟨18440,-118687⟩,⟨-83,-9130⟩,⟨2157,-32760⟩⟩,⟨6,-39⟩,⟨⟨0,1⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨-12,-11⟩⟩,⟨⟨⟨3248,-807⟩,⟨-87,-112⟩,⟨144,675⟩⟩,⟨72,-33⟩,⟨⟨-1,-1⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨-8,9⟩⟩,⟨⟨⟨8048,-3347⟩,⟨18,634⟩,⟨-2130,-1166⟩⟩,⟨-24,99⟩,⟨⟨1,0⟩,⟨-1,0⟩,⟨0,0⟩⟩,⟨-34,-9⟩⟩,⟨⟨⟨-3585,-1604⟩,⟨-268,-89⟩,⟨-1055,-410⟩⟩,⟨57,-30⟩,⟨⟨-1,1⟩,⟨-1,1⟩,⟨0,0⟩⟩,⟨18,-13⟩⟩,⟨⟨⟨-2084,-241⟩,⟨-150,321⟩,⟨-1772,-1422⟩⟩,⟨48,-237⟩,⟨⟨-1,0⟩,⟨0,1⟩,⟨0,0⟩⟩,⟨87,56⟩⟩,⟨⟨⟨-288,1059⟩,⟨-45,155⟩,⟨167,-649⟩⟩,⟨-90,-57⟩,⟨⟨0,0⟩,⟨1,-1⟩,⟨0,0⟩⟩,⟨-2,15⟩⟩,⟨⟨⟨563,880⟩,⟨60,-139⟩,⟨-407,-202⟩⟩,⟨15,24⟩,⟨⟨1,0⟩,⟨1,1⟩,⟨0,0⟩⟩,⟨6,-11⟩⟩,⟨⟨⟨1920,98353⟩,⟨926,6532⟩,⟨4597,24520⟩⟩,⟨21,-84⟩,⟨⟨-1,1⟩,⟨-1,1⟩,⟨0,0⟩⟩,⟨-18,8⟩⟩,⟨⟨⟨4110,751⟩,⟨-129,-146⟩,⟨-637,-219⟩⟩,⟨-138,-75⟩,⟨⟨-1,1⟩,⟨0,-1⟩,⟨0,0⟩⟩,⟨51,121⟩⟩,⟨⟨⟨-52821,-40780⟩,⟨-99,3498⟩,⟨11357,-10811⟩⟩,⟨123,-108⟩,⟨⟨1,-1⟩,⟨-1,-1⟩,⟨0,0⟩⟩,⟨20,63⟩⟩,⟨⟨⟨-451,-7640⟩,⟨436,396⟩,⟨-1377,755⟩⟩,⟨153,-48⟩,⟨⟨1,0⟩,⟨1,0⟩,⟨0,0⟩⟩,⟨16,3⟩⟩,⟨⟨⟨55334,-11299⟩,⟨4068,-1406⟩,⟨14866,-3678⟩⟩,⟨-210,-9⟩,⟨⟨0,1⟩,⟨0,1⟩,⟨0,0⟩⟩,⟨-46,-36⟩⟩,⟨⟨⟨21737,-15758⟩,⟨3036,3153⟩,⟨-15775,-7530⟩⟩,⟨213,-42⟩,⟨⟨1,0⟩,⟨0,-1⟩,⟨0,0⟩⟩,⟨-18,-1⟩⟩,⟨⟨⟨-3900,-329⟩,⟨122,332⟩,⟨674,-784⟩⟩,⟨48,93⟩,⟨⟨-1,1⟩,⟨1,-1⟩,⟨0,0⟩⟩,⟨-3,31⟩⟩,⟨⟨⟨8811,5872⟩,⟨266,-1370⟩,⟨-3572,-704⟩⟩,⟨147,-48⟩,⟨⟨-1,1⟩,⟨-1,1⟩,⟨0,0⟩⟩,⟨12,-46⟩⟩,⟨⟨⟨-1028,-533⟩,⟨-36,-127⟩,⟨47,495⟩⟩,⟨30,99⟩,⟨⟨0,-1⟩,⟨0,-1⟩,⟨0,0⟩⟩,⟨11,66⟩⟩,⟨⟨⟨-23861,20984⟩,⟨2925,4146⟩,⟨10114,-2397⟩⟩,⟨-249,-210⟩,⟨⟨-1,0⟩,⟨0,1⟩,⟨0,0⟩⟩,⟨-12,-79⟩⟩,⟨⟨⟨20808,-8835⟩,⟨1062,-1658⟩,⟨8122,-6272⟩⟩,⟨360,-141⟩,⟨⟨0,0⟩,⟨-1,1⟩,⟨0,0⟩⟩,⟨-236,-51⟩⟩,⟨⟨⟨-9846,12433⟩,⟨-453,161⟩,⟨669,2683⟩⟩,⟨-12,-87⟩,⟨⟨-1,1⟩,⟨-1,0⟩,⟨0,0⟩⟩,⟨18,-34⟩⟩,⟨⟨⟨37807,8052⟩,⟨-1555,2580⟩,⟨-4436,-9453⟩⟩,⟨33,-12⟩,⟨⟨1,1⟩,⟨0,1⟩,⟨0,0⟩⟩,⟨18,-2⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre1 : ∀ i, prepared (obj ⟨1,0⟩ ⟨47,11⟩ ⟨2,1⟩ ⟨107159812,239141716⟩) ⟨47,11⟩ ⟨107159812,239141716⟩ (picked vs1 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject1 : ∀ i j, Arrives (picked vs1 i).w (picked vs1 j) → i=j := by
  apply injectTags _ (⟨9,16,4⟩ : Place 41) (⟨10,54,16⟩ : Place 101) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc1 : ∀ i : Fin 25, (test left ⟨47,11⟩ ⟨107159812,239141716⟩ (picked vs1 i).w && test right ⟨47,11⟩ ⟨107159812,239141716⟩ (picked vs1 i).w) = true → i.val ∈ [10, 17] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut0 : Reject ⟨47,11⟩ ⟨107159812,239141716⟩ (3*(picked vs0 ⟨0,by decide⟩).t) (picked vs0 ⟨0,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨107159812,239141716⟩ ⟨90692268,74224724⟩ ⟨1,0⟩ _ ⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩ 5757
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨2,1⟩:G)^5*(⟨13,8⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨2,1⟩:G)^4*(⟨13,8⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (lost5 (p:=⟨2,1⟩) (q:=⟨2,-1⟩) (fromPrime (by decide)) (by decide) (cpCert ⟨-1,0⟩ (by decide)) (special5 _ _) 4) (cpCert ⟨-4,2⟩ (by decide))) (loses (oddOk (p:=233) (n:=7) (j:=1737310177621332288) (m:=(⟨13,8⟩:G)^5) (by decide) (by decide) (by decide) ⟨13,8⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨341282,306100⟩ (by decide)))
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
lemma cut23 : Reject ⟨47,11⟩ ⟨107159812,239141716⟩ (3*(picked vs0 ⟨23,by decide⟩).t) (picked vs0 ⟨23,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨107159812,239141716⟩ ⟨90692268,74224724⟩ ⟨1,0⟩ _ ⟨⟨-146861479,-14541890⟩,⟨80970298,-117527284⟩,⟨-49629406,-1951841⟩⟩ 65790
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨2,1⟩:G)^5*(⟨13,8⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨2,1⟩:G)^4*(⟨13,8⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (lost5 (p:=⟨2,1⟩) (q:=⟨2,-1⟩) (fromPrime (by decide)) (by decide) (cpCert ⟨-1,0⟩ (by decide)) (special5 _ _) 4) (cpCert ⟨-4,2⟩ (by decide))) (loses (oddOk (p:=233) (n:=7) (j:=1737310177621332288) (m:=(⟨13,8⟩:G)^5) (by decide) (by decide) (by decide) ⟨13,8⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨341282,306100⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨158,-253⟩,⟨-36,124⟩,⟨-265,210⟩⟩ ⟨⟨111,33⟩,⟨301,381⟩,⟨59,199⟩⟩ ⟨⟨-233,-235⟩,⟨451,172⟩,⟨-143,-137⟩⟩ ⟨201,268⟩ ⟨222,-413⟩ ⟨655,-471⟩ (by decide +kernel))
  case hb => exact cpCert ⟨-45993983,-112068920⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut35 : Reject ⟨47,11⟩ ⟨107159812,239141716⟩ (3*(picked vs1 ⟨10,by decide⟩).t) (picked vs1 ⟨10,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨107159812,239141716⟩ ⟨90692268,74224724⟩ ⟨-30,-19⟩ _ ⟨⟨-3159442240,3707314737⟩,⟨3507983285,6986371⟩,⟨319922833,-2703160547⟩⟩ 152544
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨2,1⟩:G)^5*(⟨13,8⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨2,1⟩:G)^4*(⟨13,8⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (lost5 (p:=⟨2,1⟩) (q:=⟨2,-1⟩) (fromPrime (by decide)) (by decide) (cpCert ⟨-1,0⟩ (by decide)) (special5 _ _) 4) (cpCert ⟨-4,2⟩ (by decide))) (loses (oddOk (p:=233) (n:=7) (j:=1737310177621332288) (m:=(⟨13,8⟩:G)^5) (by decide) (by decide) (by decide) ⟨13,8⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨341282,306100⟩ (by decide)))
  case boosted =>
    unfold boost
    refine ⟨cpCert ⟨15,13⟩ (by decide +kernel),.inr ⟨divCert (by decide +kernel),
      cpCert ⟨776547,-2613927⟩ (by decide +kernel),divCert (by decide +kernel),
      divCert (by decide +kernel),divCert (by decide +kernel)⟩⟩
  case cut => exact (rule _ _ _ ⟨⟨7,543⟩,⟨-380,518⟩,⟨544,-141⟩⟩ ⟨⟨350,-1188⟩,⟨278,11⟩,⟨1446,659⟩⟩ ⟨⟨-1115,-113⟩,⟨754,996⟩,⟨-917,1082⟩⟩ ⟨588,-711⟩ ⟨-811,1381⟩ ⟨-1278,1908⟩ (by decide +kernel))
  case hb => exact cpCert ⟨-93910367,-28767088⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut42 : Reject ⟨47,11⟩ ⟨107159812,239141716⟩ (3*(picked vs1 ⟨17,by decide⟩).t) (picked vs1 ⟨17,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨107159812,239141716⟩ ⟨90692268,74224724⟩ ⟨71,-14⟩ _ ⟨⟨-2753423670,1943059997⟩,⟨1358606732,-6346196118⟩,⟨-4998167141,6463287944⟩⟩ 537021
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨2,1⟩:G)^5*(⟨13,8⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨2,1⟩:G)^4*(⟨13,8⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (lost5 (p:=⟨2,1⟩) (q:=⟨2,-1⟩) (fromPrime (by decide)) (by decide) (cpCert ⟨-1,0⟩ (by decide)) (special5 _ _) 4) (cpCert ⟨-4,2⟩ (by decide))) (loses (oddOk (p:=233) (n:=7) (j:=1737310177621332288) (m:=(⟨13,8⟩:G)^5) (by decide) (by decide) (by decide) ⟨13,8⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨341282,306100⟩ (by decide)))
  case boosted =>
    unfold boost
    refine ⟨cpCert ⟨4,18⟩ (by decide +kernel),.inr ⟨divCert (by decide +kernel),
      cpCert ⟨-49260114,756916368⟩ (by decide +kernel),divCert (by decide +kernel),
      divCert (by decide +kernel),divCert (by decide +kernel)⟩⟩
  case cut => exact (rule _ _ _ ⟨⟨-602,760⟩,⟨-45,-46⟩,⟨360,272⟩⟩ ⟨⟨938,-743⟩,⟨733,-1751⟩,⟨1397,58⟩⟩ ⟨⟨1078,-112⟩,⟨-1192,1459⟩,⟨862,2362⟩⟩ ⟨-503,-8⟩ ⟨-1625,1615⟩ ⟨-1209,1411⟩ (by decide +kernel))
  case hb => exact cpCert ⟨19539713,-59107992⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny0 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨1,0⟩:G) ⟨47,11⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (1 : Cb (⟨1,0⟩:G) ⟨47,11⟩) ⟨47,11⟩ ⟨107159812,239141716⟩ := by
  apply noExit φ S _ _ _ vs0 [0, 23] inject0 pre0 loc0
  intro i hi
  simp at hi
  rcases hi with hi|hi
  · obtain rfl : i = ⟨0,by decide⟩ := Fin.ext hi
    exact cut0
  · obtain rfl : i = ⟨23,by decide⟩ := Fin.ext hi
    exact cut23
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny1 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨1,0⟩:G) ⟨47,11⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (obj ⟨1,0⟩ ⟨47,11⟩ ⟨2,1⟩ ⟨107159812,239141716⟩) ⟨47,11⟩ ⟨107159812,239141716⟩ := by
  apply noExit φ S _ _ _ vs1 [10, 17] inject1 pre1 loc1
  intro i hi
  simp at hi
  rcases hi with hi|hi
  · obtain rfl : i = ⟨10,by decide⟩ := Fin.ext hi
    exact cut35
  · obtain rfl : i = ⟨17,by decide⟩ := Fin.ext hi
    exact cut42
end F40
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma done40 (clh : Squarefree ((⟨1,0⟩:G)*⟨47,11⟩) → Short ⟨1,0⟩ ⟨47,11⟩) : ¬ bad ⟨47,11⟩ := by
  have he : Squarefree (⟨1,0⟩:G) := (by exact IsUnit.squarefree (Zsqrtd.norm_eq_one_iff.mp (by decide)))
  have hf : Squarefree (⟨47,11⟩:G) := (sfTwo ⟨1,-1⟩ ⟨18,29⟩ (by decide) (cp (by decide)) (by decide) (sfTwo ⟨2,1⟩ ⟨13,8⟩ (by decide) (cp (by decide)) (by decide) (sfPrime (by decide))))
  have hp : IsCoprime (⟨1,0⟩:G) ⟨47,11⟩ := (cp (by decide))
  have hh := clh (squarefree_mul_iff.mpr ⟨hp.isRelPrime,he,hf⟩)
  obtain ⟨K,_,_,φ,S⟩ := construct (by decide) he hf hp
    (lower hh (mul_ne_zero he.ne_zero hf.ne_zero))
  apply splitCase (e:=⟨1,0⟩) (f:=⟨47,11⟩) _ ⟨1,0⟩ ⟨2,1⟩ (by decide) (by decide)
    (by unfold multiple;decide)
  · exact F40.deny0 φ S
  · right; right; exact F40.deny1 φ S
namespace F41
def vs0 : List (Rep ⟨1,0⟩ ⟨45,19⟩) := [⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-1318,1843⟩,⟨-43,184⟩,⟨-353,636⟩⟩,⟨-12,-17⟩,⟨⟨-1318,1843⟩,⟨-43,184⟩,⟨-353,636⟩⟩,⟨-5,2⟩⟩,⟨⟨⟨2,-13⟩,⟨0,0⟩,⟨-3,2⟩⟩,⟨5,2⟩,⟨⟨2,-13⟩,⟨0,0⟩,⟨-3,2⟩⟩,⟨0,2⟩⟩,⟨⟨⟨-1775,110⟩,⟨42,-185⟩,⟨265,550⟩⟩,⟨-13,-60⟩,⟨⟨-1775,110⟩,⟨42,-185⟩,⟨265,550⟩⟩,⟨24,-2⟩⟩,⟨⟨⟨165,52⟩,⟨-5,12⟩,⟨-40,-86⟩⟩,⟨-21,-20⟩,⟨⟨165,52⟩,⟨-5,12⟩,⟨-40,-86⟩⟩,⟨-6,2⟩⟩,⟨⟨⟨6884,-19773⟩,⟨-1618,347⟩,⟨2903,3827⟩⟩,⟨-164,125⟩,⟨⟨6884,-19773⟩,⟨-1618,347⟩,⟨2903,3827⟩⟩,⟨-68,6⟩⟩,⟨⟨⟨-1074,6627⟩,⟨743,-880⟩,⟨-1814,1410⟩⟩,⟨-266,-129⟩,⟨⟨-1074,6627⟩,⟨743,-880⟩,⟨-1814,1410⟩⟩,⟨110,-151⟩⟩,⟨⟨⟨-3610,-7811⟩,⟨-218,604⟩,⟨2350,-96⟩⟩,⟨26,11⟩,⟨⟨-3610,-7811⟩,⟨-218,604⟩,⟨2350,-96⟩⟩,⟨12,22⟩⟩,⟨⟨⟨58,213⟩,⟨-6,-25⟩,⟨-165,126⟩⟩,⟨50,13⟩,⟨⟨58,213⟩,⟨-6,-25⟩,⟨-165,126⟩⟩,⟨20,35⟩⟩,⟨⟨⟨3906,-1403⟩,⟨-223,-75⟩,⟨-607,482⟩⟩,⟨129,-74⟩,⟨⟨3906,-1403⟩,⟨-223,-75⟩,⟨-607,482⟩⟩,⟨80,40⟩⟩,⟨⟨⟨176,-187⟩,⟨11,-10⟩,⟨19,-55⟩⟩,⟨22,5⟩,⟨⟨176,-187⟩,⟨11,-10⟩,⟨19,-55⟩⟩,⟨8,0⟩⟩,⟨⟨⟨543,-1368⟩,⟨307,388⟩,⟨2195,-133⟩⟩,⟨-11,54⟩,⟨⟨543,-1368⟩,⟨307,388⟩,⟨2195,-133⟩⟩,⟨-35,26⟩⟩,⟨⟨⟨-390,581⟩,⟨51,-10⟩,⟨-106,-160⟩⟩,⟨-8,-5⟩,⟨⟨-390,581⟩,⟨51,-10⟩,⟨-106,-160⟩⟩,⟨2,8⟩⟩,⟨⟨⟨-657,3118⟩,⟨184,-155⟩,⟨-677,-397⟩⟩,⟨5,8⟩,⟨⟨-657,3118⟩,⟨184,-155⟩,⟨-677,-397⟩⟩,⟨4,-1⟩⟩,⟨⟨⟨-461,36⟩,⟨29,32⟩,⟨88,-73⟩⟩,⟨-35,12⟩,⟨⟨-461,36⟩,⟨29,32⟩,⟨88,-73⟩⟩,⟨12,-15⟩⟩,⟨⟨⟨-22,-39⟩,⟨3,0⟩,⟨-5,9⟩⟩,⟨4,5⟩,⟨⟨-22,-39⟩,⟨3,0⟩,⟨-5,9⟩⟩,⟨-2,-1⟩⟩,⟨⟨⟨50,255⟩,⟨-20,-1⟩,⟨49,-53⟩⟩,⟨8,3⟩,⟨⟨50,255⟩,⟨-20,-1⟩,⟨49,-53⟩⟩,⟨-2,-1⟩⟩,⟨⟨⟨1070,-307⟩,⟨-3,76⟩,⟨-251,-156⟩⟩,⟨-10,-33⟩,⟨⟨1070,-307⟩,⟨-3,76⟩,⟨-251,-156⟩⟩,⟨-13,9⟩⟩,⟨⟨⟨278,-349⟩,⟨25,-88⟩,⟨281,-151⟩⟩,⟨42,-7⟩,⟨⟨278,-349⟩,⟨25,-88⟩,⟨281,-151⟩⟩,⟨-9,-10⟩⟩,⟨⟨⟨5784,15283⟩,⟨-1029,293⟩,⟨2023,-3364⟩⟩,⟨193,-38⟩,⟨⟨5784,15283⟩,⟨-1029,293⟩,⟨2023,-3364⟩⟩,⟨-91,-74⟩⟩,⟨⟨⟨1802,133⟩,⟨331,-6⟩,⟨337,1047⟩⟩,⟨16,-159⟩,⟨⟨1802,133⟩,⟨331,-6⟩,⟨337,1047⟩⟩,⟨41,-42⟩⟩,⟨⟨⟨147,4174⟩,⟨333,-141⟩,⟨-433,-551⟩⟩,⟨-7,-112⟩,⟨⟨147,4174⟩,⟨333,-141⟩,⟨-433,-551⟩⟩,⟨18,-43⟩⟩,⟨⟨⟨-501,196⟩,⟨46,26⟩,⟨2,-177⟩⟩,⟨26,-21⟩,⟨⟨-501,196⟩,⟨46,26⟩,⟨2,-177⟩⟩,⟨-1,11⟩⟩,⟨⟨⟨-77068,-12081⟩,⟨-5821,657⟩,⟨-21397,-394⟩⟩,⟨-113,28⟩,⟨⟨-77068,-12081⟩,⟨-5821,657⟩,⟨-21397,-394⟩⟩,⟨-8,-27⟩⟩,⟨⟨⟨369,1590⟩,⟨-25,-50⟩,⟨-191,-316⟩⟩,⟨-63,-52⟩,⟨⟨369,1590⟩,⟨-25,-50⟩,⟨-191,-316⟩⟩,⟨-25,7⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre0 : ∀ i, prepared (1 : Cb (⟨1,0⟩:G) ⟨45,19⟩) ⟨45,19⟩ ⟨-115110900,253140724⟩ (picked vs0 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject0 : ∀ i j, Arrives (picked vs0 i).w (picked vs0 j) → i=j := by
  apply injectTags _ (⟨9,36,6⟩ : Place 41) (⟨53,180,112⟩ : Place 281) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc0 : ∀ i : Fin 25, (test left ⟨45,19⟩ ⟨-115110900,253140724⟩ (picked vs0 i).w && test right ⟨45,19⟩ ⟨-115110900,253140724⟩ (picked vs0 i).w) = true → i.val ∈ [] := by decide +kernel
def vs1 : List (Rep ⟨1,0⟩ ⟨45,19⟩) := [⟨⟨⟨-7778,-2725⟩,⟨-438,-170⟩,⟨-1955,-493⟩⟩,⟨-42,165⟩,⟨⟨1,1⟩,⟨1,-1⟩,⟨0,0⟩⟩,⟨61,-63⟩⟩,⟨⟨⟨15236,15699⟩,⟨1122,-554⟩,⟨14,1402⟩⟩,⟨108,-147⟩,⟨⟨0,-1⟩,⟨-1,1⟩,⟨0,0⟩⟩,⟨-144,2⟩⟩,⟨⟨⟨345,420⟩,⟨-53,6⟩,⟨105,-131⟩⟩,⟨39,-6⟩,⟨⟨0,0⟩,⟨0,1⟩,⟨0,0⟩⟩,⟨-8,9⟩⟩,⟨⟨⟨1442,5953⟩,⟨243,-409⟩,⟨-1690,-269⟩⟩,⟨51,-30⟩,⟨⟨-1,-1⟩,⟨-1,1⟩,⟨0,0⟩⟩,⟨-14,15⟩⟩,⟨⟨⟨3652,-34791⟩,⟨-405,-2515⟩,⟨-476,-9421⟩⟩,⟨45,-78⟩,⟨⟨0,1⟩,⟨1,-1⟩,⟨0,0⟩⟩,⟨-48,-22⟩⟩,⟨⟨⟨-1571,14040⟩,⟨558,590⟩,⟨2158,3776⟩⟩,⟨117,-240⟩,⟨⟨0,1⟩,⟨1,-1⟩,⟨0,0⟩⟩,⟨39,89⟩⟩,⟨⟨⟨1255,-14880⟩,⟨-802,668⟩,⟨3448,2050⟩⟩,⟨-21,84⟩,⟨⟨0,1⟩,⟨1,1⟩,⟨0,0⟩⟩,⟨-7,54⟩⟩,⟨⟨⟨-135928,-178499⟩,⟨15842,-6164⟩,⟨-17010,58116⟩⟩,⟨-180,-177⟩,⟨⟨-1,-1⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨-105,47⟩⟩,⟨⟨⟨4365,9220⟩,⟨-746,138⟩,⟨1270,-2471⟩⟩,⟨30,-27⟩,⟨⟨-1,0⟩,⟨1,1⟩,⟨0,0⟩⟩,⟨-12,-2⟩⟩,⟨⟨⟨1612,10931⟩,⟨-921,778⟩,⟨-1370,5933⟩⟩,⟨-96,309⟩,⟨⟨1,1⟩,⟨1,-1⟩,⟨0,0⟩⟩,⟨-53,-54⟩⟩,⟨⟨⟨34572,-7851⟩,⟨-2110,-842⟩,⟨-1801,7166⟩⟩,⟨153,222⟩,⟨⟨0,0⟩,⟨-1,-1⟩,⟨0,0⟩⟩,⟨6,8⟩⟩,⟨⟨⟨-7352,-11801⟩,⟨-1419,414⟩,⟨1924,3461⟩⟩,⟨-6,-405⟩,⟨⟨-1,1⟩,⟨1,-1⟩,⟨0,0⟩⟩,⟨120,55⟩⟩,⟨⟨⟨-146965,-50744⟩,⟨-7245,1355⟩,⟨-25834,-16400⟩⟩,⟨195,-372⟩,⟨⟨-1,-1⟩,⟨-1,1⟩,⟨0,0⟩⟩,⟨61,24⟩⟩,⟨⟨⟨-29231,29086⟩,⟨2275,858⟩,⟨-4598,-9768⟩⟩,⟨-441,-210⟩,⟨⟨-1,1⟩,⟨1,0⟩,⟨0,0⟩⟩,⟨-123,-154⟩⟩,⟨⟨⟨-3183,-2428⟩,⟨244,-1089⟩,⟨3065,-56⟩⟩,⟨-9,174⟩,⟨⟨1,0⟩,⟨-1,1⟩,⟨0,0⟩⟩,⟨-75,44⟩⟩,⟨⟨⟨9699,-21400⟩,⟨-1445,-1263⟩,⟨-289,-4970⟩⟩,⟨0,-483⟩,⟨⟨1,0⟩,⟨-1,1⟩,⟨0,0⟩⟩,⟨-246,-49⟩⟩,⟨⟨⟨50,-395⟩,⟨6,-5⟩,⟨-12,124⟩⟩,⟨-12,27⟩,⟨⟨-1,-1⟩,⟨0,1⟩,⟨0,0⟩⟩,⟨15,-5⟩⟩,⟨⟨⟨-1394,2431⟩,⟨220,-54⟩,⟨-497,-636⟩⟩,⟨-45,24⟩,⟨⟨-1,1⟩,⟨1,0⟩,⟨0,0⟩⟩,⟨-30,-22⟩⟩,⟨⟨⟨5908,377⟩,⟨265,484⟩,⟨-2228,-1689⟩⟩,⟨114,-111⟩,⟨⟨1,1⟩,⟨1,0⟩,⟨0,0⟩⟩,⟨76,66⟩⟩,⟨⟨⟨24514,-2039⟩,⟨-1547,-1286⟩,⟨-2400,6651⟩⟩,⟨-156,-99⟩,⟨⟨-1,1⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨15,136⟩⟩,⟨⟨⟨1465,1648⟩,⟨13,-154⟩,⟨-535,180⟩⟩,⟨-3,42⟩,⟨⟨-1,1⟩,⟨-1,0⟩,⟨0,0⟩⟩,⟨16,-9⟩⟩,⟨⟨⟨8932,5959⟩,⟨-122,-826⟩,⟨-2716,1623⟩⟩,⟨-39,114⟩,⟨⟨-1,1⟩,⟨-1,0⟩,⟨0,0⟩⟩,⟨91,-30⟩⟩,⟨⟨⟨-362,493⟩,⟨40,-8⟩,⟨-120,-87⟩⟩,⟨33,18⟩,⟨⟨-1,1⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨-15,-8⟩⟩,⟨⟨⟨-1647,-3168⟩,⟨537,-173⟩,⟨365,1812⟩⟩,⟨102,105⟩,⟨⟨0,0⟩,⟨-1,0⟩,⟨0,0⟩⟩,⟨29,-63⟩⟩,⟨⟨⟨-2473,1290⟩,⟨-121,81⟩,⟨639,396⟩⟩,⟨-150,21⟩,⟨⟨0,-1⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨-110,-75⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre1 : ∀ i, prepared (obj ⟨1,0⟩ ⟨45,19⟩ ⟨0,2⟩ ⟨-115110900,253140724⟩) ⟨45,19⟩ ⟨-115110900,253140724⟩ (picked vs1 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject1 : ∀ i j, Arrives (picked vs1 i).w (picked vs1 j) → i=j := by
  apply injectTags _ (⟨9,36,6⟩ : Place 41) (⟨53,180,112⟩ : Place 281) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc1 : ∀ i : Fin 25, (test left ⟨45,19⟩ ⟨-115110900,253140724⟩ (picked vs1 i).w && test right ⟨45,19⟩ ⟨-115110900,253140724⟩ (picked vs1 i).w) = true → i.val ∈ [] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny0 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨1,0⟩:G) ⟨45,19⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (1 : Cb (⟨1,0⟩:G) ⟨45,19⟩) ⟨45,19⟩ ⟨-115110900,253140724⟩ := by
  apply noExit φ S _ _ _ vs0 [] inject0 pre0 loc0
  intro i hi
  simp at hi
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny1 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨1,0⟩:G) ⟨45,19⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (obj ⟨1,0⟩ ⟨45,19⟩ ⟨0,2⟩ ⟨-115110900,253140724⟩) ⟨45,19⟩ ⟨-115110900,253140724⟩ := by
  apply noExit φ S _ _ _ vs1 [] inject1 pre1 loc1
  intro i hi
  simp at hi
end F41
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma done41 (clh : Squarefree ((⟨1,0⟩:G)*⟨45,19⟩) → Short ⟨1,0⟩ ⟨45,19⟩) : ¬ bad ⟨45,19⟩ := by
  have he : Squarefree (⟨1,0⟩:G) := (by exact IsUnit.squarefree (Zsqrtd.norm_eq_one_iff.mp (by decide)))
  have hf : Squarefree (⟨45,19⟩:G) := (sfTwo ⟨1,-1⟩ ⟨13,32⟩ (by decide) (cp (by decide)) (by decide) (sfPrime (by decide)))
  have hp : IsCoprime (⟨1,0⟩:G) ⟨45,19⟩ := (cp (by decide))
  have hh := clh (squarefree_mul_iff.mpr ⟨hp.isRelPrime,he,hf⟩)
  obtain ⟨K,_,_,φ,S⟩ := construct (by decide) he hf hp
    (lower hh (mul_ne_zero he.ne_zero hf.ne_zero))
  apply splitCase (e:=⟨1,0⟩) (f:=⟨45,19⟩) _ ⟨1,0⟩ ⟨0,2⟩ (by decide) (by decide)
    (by unfold multiple;decide)
  · exact F41.deny0 φ S
  · right; right; exact F41.deny1 φ S
namespace F42
def vs0 : List (Rep ⟨1,0⟩ ⟨37,33⟩) := [⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨20,-117⟩,⟨-4,0⟩,⟨10,48⟩⟩,⟨20,-3⟩,⟨⟨20,-117⟩,⟨-4,0⟩,⟨10,48⟩⟩,⟨0,4⟩⟩,⟨⟨⟨1386,685⟩,⟨98,-21⟩,⟨322,88⟩⟩,⟨18,13⟩,⟨⟨1386,685⟩,⟨98,-21⟩,⟨322,88⟩⟩,⟨6,5⟩⟩,⟨⟨⟨-426,-511⟩,⟨-6,-39⟩,⟨120,258⟩⟩,⟨18,37⟩,⟨⟨-426,-511⟩,⟨-6,-39⟩,⟨120,258⟩⟩,⟨-12,17⟩⟩,⟨⟨⟨151,190⟩,⟨57,-17⟩,⟨95,-130⟩⟩,⟨18,23⟩,⟨⟨151,190⟩,⟨57,-17⟩,⟨95,-130⟩⟩,⟨0,2⟩⟩,⟨⟨⟨237,-2766⟩,⟨-86,-94⟩,⟨97,-719⟩⟩,⟨89,-54⟩,⟨⟨237,-2766⟩,⟨-86,-94⟩,⟨97,-719⟩⟩,⟨-31,-37⟩⟩,⟨⟨⟨4278,-1819⟩,⟨111,-98⟩,⟨1171,4⟩⟩,⟨-100,1⟩,⟨⟨4278,-1819⟩,⟨111,-98⟩,⟨1171,4⟩⟩,⟨36,48⟩⟩,⟨⟨⟨730,-2461⟩,⟨174,57⟩,⟨-594,340⟩⟩,⟨-2,-33⟩,⟨⟨730,-2461⟩,⟨174,57⟩,⟨-594,340⟩⟩,⟨3,12⟩⟩,⟨⟨⟨-1183,130⟩,⟨48,35⟩,⟨39,-316⟩⟩,⟨-5,56⟩,⟨⟨-1183,130⟩,⟨48,35⟩,⟨39,-316⟩⟩,⟨-14,17⟩⟩,⟨⟨⟨-4535,-4166⟩,⟨147,218⟩,⟨912,-1507⟩⟩,⟨-49,-34⟩,⟨⟨-4535,-4166⟩,⟨147,218⟩,⟨912,-1507⟩⟩,⟨-6,16⟩⟩,⟨⟨⟨541,-220⟩,⟨-36,-17⟩,⟨-18,166⟩⟩,⟨23,-20⟩,⟨⟨541,-220⟩,⟨-36,-17⟩,⟨-18,166⟩⟩,⟨-7,2⟩⟩,⟨⟨⟨456,-3113⟩,⟨-155,176⟩,⟨774,360⟩⟩,⟨-2,-27⟩,⟨⟨456,-3113⟩,⟨-155,176⟩,⟨774,360⟩⟩,⟨6,6⟩⟩,⟨⟨⟨5509,-212⟩,⟨-354,-204⟩,⟨-358,1459⟩⟩,⟨12,13⟩,⟨⟨5509,-212⟩,⟨-354,-204⟩,⟨-358,1459⟩⟩,⟨0,-8⟩⟩,⟨⟨⟨478,111⟩,⟨11,31⟩,⟨142,83⟩⟩,⟨-41,30⟩,⟨⟨478,111⟩,⟨11,31⟩,⟨142,83⟩⟩,⟨-12,4⟩⟩,⟨⟨⟨7938,15433⟩,⟨117,-1339⟩,⟨-4333,1276⟩⟩,⟨-113,142⟩,⟨⟨7938,15433⟩,⟨117,-1339⟩,⟨-4333,1276⟩⟩,⟨-151,3⟩⟩,⟨⟨⟨12,109⟩,⟨-8,1⟩,⟨20,-25⟩⟩,⟨0,-7⟩,⟨⟨12,109⟩,⟨-8,1⟩,⟨20,-25⟩⟩,⟨0,3⟩⟩,⟨⟨⟨-1774,-987⟩,⟨75,-119⟩,⟨161,503⟩⟩,⟨-8,-15⟩,⟨⟨-1774,-987⟩,⟨75,-119⟩,⟨161,503⟩⟩,⟨-5,9⟩⟩,⟨⟨⟨-1073,8028⟩,⟨-591,-33⟩,⟨1839,-1546⟩⟩,⟨62,5⟩,⟨⟨-1073,8028⟩,⟨-591,-33⟩,⟨1839,-1546⟩⟩,⟨22,-7⟩⟩,⟨⟨⟨-13,-3560⟩,⟨-124,-233⟩,⟨-237,-940⟩⟩,⟨-7,-2⟩,⟨⟨-13,-3560⟩,⟨-124,-233⟩,⟨-237,-940⟩⟩,⟨4,4⟩⟩,⟨⟨⟨-5691,-4524⟩,⟨350,-407⟩,⟨173,1959⟩⟩,⟨-37,-2⟩,⟨⟨-5691,-4524⟩,⟨350,-407⟩,⟨173,1959⟩⟩,⟨17,18⟩⟩,⟨⟨⟨-2363,-1422⟩,⟨128,-187⟩,⟨328,756⟩⟩,⟨71,26⟩,⟨⟨-2363,-1422⟩,⟨128,-187⟩,⟨328,756⟩⟩,⟨-8,21⟩⟩,⟨⟨⟨1079,1048⟩,⟨55,35⟩,⟨234,20⟩⟩,⟨-21,-56⟩,⟨⟨1079,1048⟩,⟨55,35⟩,⟨234,20⟩⟩,⟨24,-34⟩⟩,⟨⟨⟨185,-426⟩,⟨39,29⟩,⟨299,42⟩⟩,⟨-64,11⟩,⟨⟨185,-426⟩,⟨39,29⟩,⟨299,42⟩⟩,⟨-32,3⟩⟩,⟨⟨⟨-14340,-15599⟩,⟨963,-1053⟩,⟨372,6030⟩⟩,⟨72,-145⟩,⟨⟨-14340,-15599⟩,⟨963,-1053⟩,⟨372,6030⟩⟩,⟨117,-30⟩⟩,⟨⟨⟨807,-726⟩,⟨-82,2⟩,⟨75,370⟩⟩,⟨20,51⟩,⟨⟨807,-726⟩,⟨-82,2⟩,⟨75,370⟩⟩,⟨-13,-1⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre0 : ∀ i, prepared (1 : Cb (⟨1,0⟩:G) ⟨37,33⟩) ⟨37,33⟩ ⟨-262871828,-143605572⟩ (picked vs0 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject0 : ∀ i j, Arrives (picked vs0 i).w (picked vs0 j) → i=j := by
  apply injectTags _ (⟨9,21,12⟩ : Place 41) (⟨32,9,3⟩ : Place 41) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc0 : ∀ i : Fin 25, (test left ⟨37,33⟩ ⟨-262871828,-143605572⟩ (picked vs0 i).w && test right ⟨37,33⟩ ⟨-262871828,-143605572⟩ (picked vs0 i).w) = true → i.val ∈ [] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny0 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨1,0⟩:G) ⟨37,33⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (1 : Cb (⟨1,0⟩:G) ⟨37,33⟩) ⟨37,33⟩ ⟨-262871828,-143605572⟩ := by
  apply noExit φ S _ _ _ vs0 [] inject0 pre0 loc0
  intro i hi
  simp at hi
end F42
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma done42 (clh : Squarefree ((⟨1,0⟩:G)*⟨37,33⟩) → Short ⟨1,0⟩ ⟨37,33⟩) : ¬ bad ⟨37,33⟩ := by
  have he : Squarefree (⟨1,0⟩:G) := (by exact IsUnit.squarefree (Zsqrtd.norm_eq_one_iff.mp (by decide)))
  have hf : Squarefree (⟨37,33⟩:G) := (sfTwo ⟨1,-1⟩ ⟨2,35⟩ (by decide) (cp (by decide)) (by decide) (sfPrime (by decide)))
  have hp : IsCoprime (⟨1,0⟩:G) ⟨37,33⟩ := (cp (by decide))
  have hh := clh (squarefree_mul_iff.mpr ⟨hp.isRelPrime,he,hf⟩)
  obtain ⟨K,_,_,φ,S⟩ := construct (by decide) he hf hp
    (lower hh (mul_ne_zero he.ne_zero hf.ne_zero))
  apply splitCase (e:=⟨1,0⟩) (f:=⟨37,33⟩) _ ⟨1,0⟩ ⟨1,0⟩ (by decide) (by decide)
    (by unfold multiple;decide)
  · exact F42.deny0 φ S
  · right;left;unfold multiple;decide
namespace F43
def vs0 : List (Rep ⟨1,0⟩ ⟨43,25⟩) := [⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨525,-7564⟩,⟨-153,-548⟩,⟨-179,-2060⟩⟩,⟨-43,-10⟩,⟨⟨525,-7564⟩,⟨-153,-548⟩,⟨-179,-2060⟩⟩,⟨-4,-13⟩⟩,⟨⟨⟨78,-5169⟩,⟨-106,-363⟩,⟨-171,-1326⟩⟩,⟨18,-53⟩,⟨⟨78,-5169⟩,⟨-106,-363⟩,⟨-171,-1326⟩⟩,⟨-21,13⟩⟩,⟨⟨⟨-17383,-1224⟩,⟨856,1104⟩,⟨3009,-5064⟩⟩,⟨148,193⟩,⟨⟨-17383,-1224⟩,⟨856,1104⟩,⟨3009,-5064⟩⟩,⟨1,99⟩⟩,⟨⟨⟨3878,5867⟩,⟨621,-416⟩,⟨-1462,167⟩⟩,⟨-212,143⟩,⟨⟨3878,5867⟩,⟨621,-416⟩,⟨-1462,167⟩⟩,⟨74,-11⟩⟩,⟨⟨⟨-1347,180⟩,⟨78,64⟩,⟨-424,-327⟩⟩,⟨104,-29⟩,⟨⟨-1347,180⟩,⟨78,64⟩,⟨-424,-327⟩⟩,⟨-63,-35⟩⟩,⟨⟨⟨-1283,-640⟩,⟨63,-98⟩,⟨82,426⟩⟩,⟨-19,-14⟩,⟨⟨-1283,-640⟩,⟨63,-98⟩,⟨82,426⟩⟩,⟨11,-5⟩⟩,⟨⟨⟨-1486,-3593⟩,⟨-136,-105⟩,⟨-867,-551⟩⟩,⟨-18,53⟩,⟨⟨-1486,-3593⟩,⟨-136,-105⟩,⟨-867,-551⟩⟩,⟨-28,-13⟩⟩,⟨⟨⟨-2438,-5409⟩,⟨445,-138⟩,⟨-790,1547⟩⟩,⟨34,1⟩,⟨⟨-2438,-5409⟩,⟨445,-138⟩,⟨-790,1547⟩⟩,⟨3,-8⟩⟩,⟨⟨⟨2447,18732⟩,⟨650,1239⟩,⟨1547,4913⟩⟩,⟨-9,4⟩,⟨⟨2447,18732⟩,⟨650,1239⟩,⟨1547,4913⟩⟩,⟨2,0⟩⟩,⟨⟨⟨-11311,-1194⟩,⟨222,-680⟩,⟨1923,2092⟩⟩,⟨52,-113⟩,⟨⟨-11311,-1194⟩,⟨222,-680⟩,⟨1923,2092⟩⟩,⟨-55,-10⟩⟩,⟨⟨⟨799,-2500⟩,⟨-98,92⟩,⟨319,437⟩⟩,⟨19,16⟩,⟨⟨799,-2500⟩,⟨-98,92⟩,⟨319,437⟩⟩,⟨-10,6⟩⟩,⟨⟨⟨1726,-341⟩,⟨-93,-57⟩,⟨-146,436⟩⟩,⟨-6,-31⟩,⟨⟨1726,-341⟩,⟨-93,-57⟩,⟨-146,436⟩⟩,⟨-8,-5⟩⟩,⟨⟨⟨-1184,-1067⟩,⟨-9,70⟩,⟨345,-91⟩⟩,⟨-64,-21⟩,⟨⟨-1184,-1067⟩,⟨-9,70⟩,⟨345,-91⟩⟩,⟨33,34⟩⟩,⟨⟨⟨5748,-1065⟩,⟨-407,-251⟩,⟨-450,1563⟩⟩,⟨43,-38⟩,⟨⟨5748,-1065⟩,⟨-407,-251⟩,⟨-450,1563⟩⟩,⟨-22,23⟩⟩,⟨⟨⟨157,632⟩,⟨25,40⟩,⟨51,106⟩⟩,⟨-37,-8⟩,⟨⟨157,632⟩,⟨25,40⟩,⟨51,106⟩⟩,⟨-5,9⟩⟩,⟨⟨⟨12465,2300⟩,⟨-272,82⟩,⟨-1995,-248⟩⟩,⟨54,215⟩,⟨⟨12465,2300⟩,⟨-272,82⟩,⟨-1995,-248⟩⟩,⟨-70,-93⟩⟩,⟨⟨⟨-22105,-6752⟩,⟨-1769,157⟩,⟨-6554,-896⟩⟩,⟨-93,-32⟩,⟨⟨-22105,-6752⟩,⟨-1769,157⟩,⟨-6554,-896⟩⟩,⟨11,74⟩⟩,⟨⟨⟨108,-15⟩,⟨-5,15⟩,⟨-57,-55⟩⟩,⟨-22,-15⟩,⟨⟨108,-15⟩,⟨-5,15⟩,⟨-57,-55⟩⟩,⟨6,1⟩⟩,⟨⟨⟨543,902⟩,⟨0,-45⟩,⟨-217,-54⟩⟩,⟨5,24⟩,⟨⟨543,902⟩,⟨0,-45⟩,⟨-217,-54⟩⟩,⟨1,-3⟩⟩,⟨⟨⟨-131,-82⟩,⟨-3,21⟩,⟨38,23⟩⟩,⟨22,-7⟩,⟨⟨-131,-82⟩,⟨-3,21⟩,⟨38,23⟩⟩,⟨-3,-3⟩⟩,⟨⟨⟨-1579,3912⟩,⟨276,-141⟩,⟨-853,-789⟩⟩,⟨-13,-2⟩,⟨⟨-1579,3912⟩,⟨276,-141⟩,⟨-853,-789⟩⟩,⟨4,5⟩⟩,⟨⟨⟨-83,2034⟩,⟨97,-120⟩,⟨-624,-146⟩⟩,⟨-65,2⟩,⟨⟨-83,2034⟩,⟨97,-120⟩,⟨-624,-146⟩⟩,⟨20,1⟩⟩,⟨⟨⟨-258,671⟩,⟨3,53⟩,⟨-32,205⟩⟩,⟨-9,4⟩,⟨⟨-258,671⟩,⟨3,53⟩,⟨-32,205⟩⟩,⟨-4,-2⟩⟩,⟨⟨⟨3018,-17327⟩,⟨-304,-1363⟩,⟨-275,-5379⟩⟩,⟨-122,-145⟩,⟨⟨3018,-17327⟩,⟨-304,-1363⟩,⟨-275,-5379⟩⟩,⟨49,24⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre0 : ∀ i, prepared (1 : Cb (⟨1,0⟩:G) ⟨43,25⟩) ⟨43,25⟩ ⟨-265925932,148209500⟩ (picked vs0 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject0 : ∀ i j, Arrives (picked vs0 i).w (picked vs0 j) → i=j := by
  apply injectTags _ (⟨32,16,4⟩ : Place 41) (⟨91,88,47⟩ : Place 101) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc0 : ∀ i : Fin 25, (test left ⟨43,25⟩ ⟨-265925932,148209500⟩ (picked vs0 i).w && test right ⟨43,25⟩ ⟨-265925932,148209500⟩ (picked vs0 i).w) = true → i.val ∈ [0, 6, 22] := by decide +kernel
def vs1 : List (Rep ⟨1,0⟩ ⟨43,25⟩) := [⟨⟨⟨-215,-866⟩,⟨30,43⟩,⟨62,-41⟩⟩,⟨-33,-48⟩,⟨⟨0,1⟩,⟨-1,-1⟩,⟨0,0⟩⟩,⟨-9,-1⟩⟩,⟨⟨⟨11585,-6598⟩,⟨337,1134⟩,⟨-3244,-2068⟩⟩,⟨129,60⟩,⟨⟨0,-1⟩,⟨1,-1⟩,⟨0,0⟩⟩,⟨63,77⟩⟩,⟨⟨⟨1591,1004⟩,⟨-36,118⟩,⟨-320,-118⟩⟩,⟨-21,96⟩,⟨⟨1,0⟩,⟨1,1⟩,⟨0,0⟩⟩,⟨-24,7⟩⟩,⟨⟨⟨5977,1134⟩,⟨5713,-2683⟩,⟨16072,14985⟩⟩,⟨606,-135⟩,⟨⟨-1,-1⟩,⟨0,1⟩,⟨0,0⟩⟩,⟨-190,141⟩⟩,⟨⟨⟨-1572,3469⟩,⟨-68,277⟩,⟨-588,871⟩⟩,⟨-108,-3⟩,⟨⟨1,-1⟩,⟨-1,0⟩,⟨0,0⟩⟩,⟨-17,-6⟩⟩,⟨⟨⟨-28794,183209⟩,⟨2765,13523⟩,⟨1497,50171⟩⟩,⟨72,237⟩,⟨⟨-1,1⟩,⟨1,0⟩,⟨0,0⟩⟩,⟨-119,72⟩⟩,⟨⟨⟨2204,-2689⟩,⟨59,-301⟩,⟨539,-1112⟩⟩,⟨-99,6⟩,⟨⟨0,-1⟩,⟨-1,-1⟩,⟨0,0⟩⟩,⟨-17,48⟩⟩,⟨⟨⟨9326,17839⟩,⟨-1430,-1722⟩,⟨4485,-3368⟩⟩,⟨297,-438⟩,⟨⟨-1,0⟩,⟨-1,0⟩,⟨0,0⟩⟩,⟨-416,-51⟩⟩,⟨⟨⟨-203092,-57367⟩,⟨-15420,1108⟩,⟨-56416,-5853⟩⟩,⟨255,198⟩,⟨⟨0,-1⟩,⟨0,-1⟩,⟨0,0⟩⟩,⟨110,54⟩⟩,⟨⟨⟨-12487,-33110⟩,⟨2842,-447⟩,⟨-3588,6805⟩⟩,⟨-351,174⟩,⟨⟨-1,0⟩,⟨-1,0⟩,⟨0,0⟩⟩,⟨-41,147⟩⟩,⟨⟨⟨67271,48452⟩,⟨-4365,4318⟩,⟨-1726,-22605⟩⟩,⟨57,72⟩,⟨⟨0,-1⟩,⟨0,-1⟩,⟨0,0⟩⟩,⟨-16,-15⟩⟩,⟨⟨⟨13042,33055⟩,⟨1707,1758⟩,⟨4389,7868⟩⟩,⟨120,3⟩,⟨⟨0,1⟩,⟨1,0⟩,⟨0,0⟩⟩,⟨-33,-14⟩⟩,⟨⟨⟨-65516,-45637⟩,⟨4928,1474⟩,⟨3881,1408⟩⟩,⟨405,-456⟩,⟨⟨1,0⟩,⟨-1,-1⟩,⟨0,0⟩⟩,⟨22,90⟩⟩,⟨⟨⟨24491,-7328⟩,⟨1655,-1071⟩,⟨6287,-2803⟩⟩,⟨177,42⟩,⟨⟨-1,0⟩,⟨1,-1⟩,⟨0,0⟩⟩,⟨93,142⟩⟩,⟨⟨⟨-36414,14417⟩,⟨2509,1400⟩,⟨484,-8864⟩⟩,⟨-186,-75⟩,⟨⟨-1,1⟩,⟨-1,1⟩,⟨0,0⟩⟩,⟨-12,-43⟩⟩,⟨⟨⟨-3972,-3087⟩,⟨-318,-247⟩,⟨-710,-695⟩⟩,⟨-18,75⟩,⟨⟨0,0⟩,⟨-1,1⟩,⟨0,0⟩⟩,⟨-44,-15⟩⟩,⟨⟨⟨-6423,-2306⟩,⟨252,-437⟩,⟨640,1740⟩⟩,⟨3,30⟩,⟨⟨1,-1⟩,⟨0,1⟩,⟨0,0⟩⟩,⟨0,10⟩⟩,⟨⟨⟨206710,-270019⟩,⟨17016,18518⟩,⟨-92463,4171⟩⟩,⟨-150,99⟩,⟨⟨1,0⟩,⟨-1,0⟩,⟨0,0⟩⟩,⟨-37,48⟩⟩,⟨⟨⟨-706,2331⟩,⟨192,11⟩,⟨-369,-213⟩⟩,⟨-18,105⟩,⟨⟨1,1⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨-44,51⟩⟩,⟨⟨⟨-56677,23512⟩,⟨-480,873⟩,⟨-13388,-4221⟩⟩,⟨309,114⟩,⟨⟨-1,0⟩,⟨0,1⟩,⟨0,0⟩⟩,⟨-48,-16⟩⟩,⟨⟨⟨-1621,2428⟩,⟨165,126⟩,⟨-560,-1194⟩⟩,⟨57,132⟩,⟨⟨-1,0⟩,⟨0,1⟩,⟨0,0⟩⟩,⟨18,5⟩⟩,⟨⟨⟨3236,64507⟩,⟨2499,1344⟩,⟨-1853,9528⟩⟩,⟨570,-21⟩,⟨⟨-1,0⟩,⟨0,1⟩,⟨0,0⟩⟩,⟨252,-25⟩⟩,⟨⟨⟨-474,813⟩,⟨52,121⟩,⟨19,393⟩⟩,⟨60,57⟩,⟨⟨0,0⟩,⟨0,1⟩,⟨0,0⟩⟩,⟨15,14⟩⟩,⟨⟨⟨400,2291⟩,⟨-196,157⟩,⟨-166,-362⟩⟩,⟨-18,57⟩,⟨⟨1,0⟩,⟨-1,-1⟩,⟨0,0⟩⟩,⟨7,24⟩⟩,⟨⟨⟨3749,-550⟩,⟨9,268⟩,⟨-838,-651⟩⟩,⟨3,18⟩,⟨⟨0,-1⟩,⟨0,-1⟩,⟨0,0⟩⟩,⟨-1,3⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre1 : ∀ i, prepared (obj ⟨1,0⟩ ⟨43,25⟩ ⟨1,2⟩ ⟨-265925932,148209500⟩) ⟨43,25⟩ ⟨-265925932,148209500⟩ (picked vs1 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject1 : ∀ i j, Arrives (picked vs1 i).w (picked vs1 j) → i=j := by
  apply injectTags _ (⟨32,16,4⟩ : Place 41) (⟨91,88,47⟩ : Place 101) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc1 : ∀ i : Fin 25, (test left ⟨43,25⟩ ⟨-265925932,148209500⟩ (picked vs1 i).w && test right ⟨43,25⟩ ⟨-265925932,148209500⟩ (picked vs1 i).w) = true → i.val ∈ [0, 2, 24] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut0 : Reject ⟨43,25⟩ ⟨-265925932,148209500⟩ (3*(picked vs0 ⟨0,by decide⟩).t) (picked vs0 ⟨0,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨148209500,265925932⟩ ⟨148209500,265925932⟩ ⟨1,0⟩ _ ⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩ 5757
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨34,-9⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨34,-9⟩:G)^5) (by decide) (by decide) (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=1237) (n:=7) (j:=1096446871446442057362144) (m:=(⟨34,-9⟩:G)^5) (by decide) (by decide) (by decide) ⟨34,-9⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-11988824,17573279⟩ (by decide)))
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
lemma cut6 : Reject ⟨43,25⟩ ⟨-265925932,148209500⟩ (3*(picked vs0 ⟨6,by decide⟩).t) (picked vs0 ⟨6,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨148209500,265925932⟩ ⟨148209500,265925932⟩ ⟨1,0⟩ _ ⟨⟨6036141,-150426298⟩,⟨-129527575,64062890⟩,⟨16453743,104413705⟩⟩ 92378
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨34,-9⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨34,-9⟩:G)^5) (by decide) (by decide) (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=1237) (n:=7) (j:=1096446871446442057362144) (m:=(⟨34,-9⟩:G)^5) (by decide) (by decide) (by decide) ⟨34,-9⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-11988824,17573279⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨113,184⟩,⟨-39,16⟩,⟨-641,35⟩⟩ ⟨⟨-222,-6⟩,⟨-550,324⟩,⟨233,-173⟩⟩ ⟨⟨-21,488⟩,⟨34,-673⟩,⟨251,140⟩⟩ ⟨-220,-191⟩ ⟨48,-237⟩ ⟨518,-93⟩ (by decide +kernel))
  case hb => exact cpCert ⟨-119307243,-17458724⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut22 : Reject ⟨43,25⟩ ⟨-265925932,148209500⟩ (3*(picked vs0 ⟨22,by decide⟩).t) (picked vs0 ⟨22,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨148209500,265925932⟩ ⟨148209500,265925932⟩ ⟨1,0⟩ _ ⟨⟨91875673,-110556540⟩,⟨-110781635,-93145594⟩,⟨-3244913,16181331⟩⟩ 114775
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨34,-9⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨34,-9⟩:G)^5) (by decide) (by decide) (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=1237) (n:=7) (j:=1096446871446442057362144) (m:=(⟨34,-9⟩:G)^5) (by decide) (by decide) (by decide) ⟨34,-9⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-11988824,17573279⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨-423,158⟩,⟨-410,-387⟩,⟨166,1⟩⟩ ⟨⟨39,-21⟩,⟨-457,117⟩,⟨-571,-3⟩⟩ ⟨⟨575,223⟩,⟨102,-274⟩,⟨47,62⟩⟩ ⟨396,268⟩ ⟨144,-163⟩ ⟨1,-148⟩ (by decide +kernel))
  case hb => exact cpCert ⟨47434517,-45326660⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut25 : Reject ⟨43,25⟩ ⟨-265925932,148209500⟩ (3*(picked vs1 ⟨0,by decide⟩).t) (picked vs1 ⟨0,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨148209500,265925932⟩ ⟨148209500,265925932⟩ ⟨1,0⟩ _ ⟨⟨37906714,54752925⟩,⟨54075710,-194290630⟩,⟨-192246518,-51341093⟩⟩ 97783
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨34,-9⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨34,-9⟩:G)^5) (by decide) (by decide) (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=1237) (n:=7) (j:=1096446871446442057362144) (m:=(⟨34,-9⟩:G)^5) (by decide) (by decide) (by decide) ⟨34,-9⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-11988824,17573279⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨-157,40⟩,⟨-169,111⟩,⟨-185,-36⟩⟩ ⟨⟨18,-624⟩,⟨-473,325⟩,⟨234,444⟩⟩ ⟨⟨52,170⟩,⟨-633,472⟩,⟨774,-196⟩⟩ ⟨199,-32⟩ ⟨50,-161⟩ ⟨273,561⟩ (by decide +kernel))
  case hb => exact cpCert ⟨-84260575,-163544040⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut27 : Reject ⟨43,25⟩ ⟨-265925932,148209500⟩ (3*(picked vs1 ⟨2,by decide⟩).t) (picked vs1 ⟨2,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨148209500,265925932⟩ ⟨148209500,265925932⟩ ⟨1,0⟩ _ ⟨⟨136737723,-56566464⟩,⟨73935156,-169688714⟩,⟨21662756,-171438006⟩⟩ 134972
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨34,-9⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨34,-9⟩:G)^5) (by decide) (by decide) (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=1237) (n:=7) (j:=1096446871446442057362144) (m:=(⟨34,-9⟩:G)^5) (by decide) (by decide) (by decide) ⟨34,-9⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-11988824,17573279⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨-30,372⟩,⟨-40,14⟩,⟨676,5⟩⟩ ⟨⟨-444,518⟩,⟨-227,78⟩,⟨-204,90⟩⟩ ⟨⟨-244,-280⟩,⟨219,698⟩,⟨-149,-92⟩⟩ ⟨-108,-180⟩ ⟨470,352⟩ ⟨145,-169⟩ (by decide +kernel))
  case hb => exact cpCert ⟨-77407099,98321740⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut49 : Reject ⟨43,25⟩ ⟨-265925932,148209500⟩ (3*(picked vs1 ⟨24,by decide⟩).t) (picked vs1 ⟨24,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨148209500,265925932⟩ ⟨148209500,265925932⟩ ⟨1,0⟩ _ ⟨⟨-38584158,102795693⟩,⟨56799183,-34051195⟩,⟨-2242500,-134636859⟩⟩ 121192
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨34,-9⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨34,-9⟩:G)^5) (by decide) (by decide) (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=1237) (n:=7) (j:=1096446871446442057362144) (m:=(⟨34,-9⟩:G)^5) (by decide) (by decide) (by decide) ⟨34,-9⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-11988824,17573279⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨444,-122⟩,⟨-172,365⟩,⟨-139,-119⟩⟩ ⟨⟨-111,88⟩,⟨368,-360⟩,⟨-669,-38⟩⟩ ⟨⟨198,-73⟩,⟨379,-156⟩,⟨449,442⟩⟩ ⟨247,204⟩ ⟨122,67⟩ ⟨-53,-310⟩ (by decide +kernel))
  case hb => exact cpCert ⟨139653269,-74568748⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny0 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨1,0⟩:G) ⟨43,25⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (1 : Cb (⟨1,0⟩:G) ⟨43,25⟩) ⟨43,25⟩ ⟨-265925932,148209500⟩ := by
  apply noExit φ S _ _ _ vs0 [0, 6, 22] inject0 pre0 loc0
  intro i hi
  simp at hi
  rcases hi with hi|hi|hi
  · obtain rfl : i = ⟨0,by decide⟩ := Fin.ext hi
    exact cut0
  · obtain rfl : i = ⟨6,by decide⟩ := Fin.ext hi
    exact cut6
  · obtain rfl : i = ⟨22,by decide⟩ := Fin.ext hi
    exact cut22
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny1 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨1,0⟩:G) ⟨43,25⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (obj ⟨1,0⟩ ⟨43,25⟩ ⟨1,2⟩ ⟨-265925932,148209500⟩) ⟨43,25⟩ ⟨-265925932,148209500⟩ := by
  apply noExit φ S _ _ _ vs1 [0, 2, 24] inject1 pre1 loc1
  intro i hi
  simp at hi
  rcases hi with hi|hi|hi
  · obtain rfl : i = ⟨0,by decide⟩ := Fin.ext hi
    exact cut25
  · obtain rfl : i = ⟨2,by decide⟩ := Fin.ext hi
    exact cut27
  · obtain rfl : i = ⟨24,by decide⟩ := Fin.ext hi
    exact cut49
end F43
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma done43 (clh : Squarefree ((⟨1,0⟩:G)*⟨43,25⟩) → Short ⟨1,0⟩ ⟨43,25⟩) : ¬ bad ⟨43,25⟩ := by
  have he : Squarefree (⟨1,0⟩:G) := (by exact IsUnit.squarefree (Zsqrtd.norm_eq_one_iff.mp (by decide)))
  have hf : Squarefree (⟨43,25⟩:G) := (sfTwo ⟨1,-1⟩ ⟨9,34⟩ (by decide) (cp (by decide)) (by decide) (sfPrime (by decide)))
  have hp : IsCoprime (⟨1,0⟩:G) ⟨43,25⟩ := (cp (by decide))
  have hh := clh (squarefree_mul_iff.mpr ⟨hp.isRelPrime,he,hf⟩)
  obtain ⟨K,_,_,φ,S⟩ := construct (by decide) he hf hp
    (lower hh (mul_ne_zero he.ne_zero hf.ne_zero))
  apply splitCase (e:=⟨1,0⟩) (f:=⟨43,25⟩) _ ⟨1,0⟩ ⟨1,2⟩ (by decide) (by decide)
    (by unfold multiple;decide)
  · exact F43.deny0 φ S
  · right; right; exact F43.deny1 φ S
namespace F44
def vs0 : List (Rep ⟨1,0⟩ ⟨39,31⟩) := [⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨304,299⟩,⟨0,-44⟩,⟨-140,97⟩⟩,⟨-25,6⟩,⟨⟨304,299⟩,⟨0,-44⟩,⟨-140,97⟩⟩,⟨-13,-2⟩⟩,⟨⟨⟨-2577,838⟩,⟨-239,233⟩,⟨-619,593⟩⟩,⟨85,-84⟩,⟨⟨-2577,838⟩,⟨-239,233⟩,⟨-619,593⟩⟩,⟨-5,-52⟩⟩,⟨⟨⟨8623,5736⟩,⟨733,116⟩,⟨2570,924⟩⟩,⟨-27,-8⟩,⟨⟨8623,5736⟩,⟨733,116⟩,⟨2570,924⟩⟩,⟨-6,-3⟩⟩,⟨⟨⟨-787,-30⟩,⟨-271,198⟩,⟨-1031,-390⟩⟩,⟨99,-74⟩,⟨⟨-787,-30⟩,⟨-271,198⟩,⟨-1031,-390⟩⟩,⟨6,30⟩⟩,⟨⟨⟨-2073,440⟩,⟨41,66⟩,⟨-74,-430⟩⟩,⟨-57,-70⟩,⟨⟨-2073,440⟩,⟨41,66⟩,⟨-74,-430⟩⟩,⟨11,-26⟩⟩,⟨⟨⟨-145,64⟩,⟨17,-35⟩,⟨-55,86⟩⟩,⟨-8,-5⟩,⟨⟨-145,64⟩,⟨17,-35⟩,⟨-55,86⟩⟩,⟨-3,1⟩⟩,⟨⟨⟨9141,2050⟩,⟨-157,652⟩,⟨-1190,-2052⟩⟩,⟨59,-10⟩,⟨⟨9141,2050⟩,⟨-157,652⟩,⟨-1190,-2052⟩⟩,⟨-36,-21⟩⟩,⟨⟨⟨564,3223⟩,⟨-73,283⟩,⟨-785,-780⟩⟩,⟨-121,134⟩,⟨⟨564,3223⟩,⟨-73,283⟩,⟨-785,-780⟩⟩,⟨-153,22⟩⟩,⟨⟨⟨-581,-734⟩,⟨-55,-33⟩,⟨-186,-185⟩⟩,⟨-6,-19⟩,⟨⟨-581,-734⟩,⟨-55,-33⟩,⟨-186,-185⟩⟩,⟨0,-9⟩⟩,⟨⟨⟨13476,-3793⟩,⟨245,991⟩,⟨-3419,-1886⟩⟩,⟨77,-60⟩,⟨⟨13476,-3793⟩,⟨245,991⟩,⟨-3419,-1886⟩⟩,⟨-7,-45⟩⟩,⟨⟨⟨340,3359⟩,⟨144,-235⟩,⟨-1002,-144⟩⟩,⟨-8,27⟩,⟨⟨340,3359⟩,⟨144,-235⟩,⟨-1002,-144⟩⟩,⟨0,4⟩⟩,⟨⟨⟨913,102⟩,⟨-65,-37⟩,⟨-111,283⟩⟩,⟨-25,-8⟩,⟨⟨913,102⟩,⟨-65,-37⟩,⟨-111,283⟩⟩,⟨-4,-11⟩⟩,⟨⟨⟨7451,-4058⟩,⟨379,-548⟩,⟨1404,-1518⟩⟩,⟨-119,-66⟩,⟨⟨7451,-4058⟩,⟨379,-548⟩,⟨1404,-1518⟩⟩,⟨-35,-75⟩⟩,⟨⟨⟨6338,-1311⟩,⟨53,473⟩,⟨-1404,-1011⟩⟩,⟨21,-10⟩,⟨⟨6338,-1311⟩,⟨53,473⟩,⟨-1404,-1011⟩⟩,⟨1,-9⟩⟩,⟨⟨⟨-10565,20802⟩,⟨698,-673⟩,⟨-6834,-3369⟩⟩,⟨373,-68⟩,⟨⟨-10565,20802⟩,⟨698,-673⟩,⟨-6834,-3369⟩⟩,⟨-54,-151⟩⟩,⟨⟨⟨-623,-102⟩,⟨-36,-113⟩,⟨214,444⟩⟩,⟨53,-20⟩,⟨⟨-623,-102⟩,⟨-36,-113⟩,⟨214,444⟩⟩,⟨-47,-10⟩⟩,⟨⟨⟨-4564,-17499⟩,⟨1304,-244⟩,⟨-2635,4099⟩⟩,⟨-28,23⟩,⟨⟨-4564,-17499⟩,⟨1304,-244⟩,⟨-2635,4099⟩⟩,⟨2,18⟩⟩,⟨⟨⟨-7590,-667⟩,⟨87,-555⟩,⟨1286,1639⟩⟩,⟨-5,12⟩,⟨⟨-7590,-667⟩,⟨87,-555⟩,⟨1286,1639⟩⟩,⟨10,-2⟩⟩,⟨⟨⟨-1268,167⟩,⟨-24,-97⟩,⟨430,162⟩⟩,⟨14,65⟩,⟨⟨-1268,167⟩,⟨-24,-97⟩,⟨430,162⟩⟩,⟨-7,-1⟩⟩,⟨⟨⟨3910,-643⟩,⟨209,254⟩,⟨-576,-247⟩⟩,⟨94,-81⟩,⟨⟨3910,-643⟩,⟨209,254⟩,⟨-576,-247⟩⟩,⟨61,21⟩⟩,⟨⟨⟨2536,609⟩,⟨-58,184⟩,⟨-348,-614⟩⟩,⟨-12,-5⟩,⟨⟨2536,609⟩,⟨-58,184⟩,⟨-348,-614⟩⟩,⟨8,2⟩⟩,⟨⟨⟨-3813,10506⟩,⟨-106,635⟩,⟨6,2426⟩⟩,⟨-75,158⟩,⟨⟨-3813,10506⟩,⟨-106,635⟩,⟨6,2426⟩⟩,⟨-137,6⟩⟩,⟨⟨⟨-7054,12715⟩,⟨960,-477⟩,⟨-2732,-2868⟩⟩,⟨-16,-15⟩,⟨⟨-7054,12715⟩,⟨960,-477⟩,⟨-2732,-2868⟩⟩,⟨0,16⟩⟩,⟨⟨⟨3718,85⟩,⟨-78,-18⟩,⟨-1252,-1732⟩⟩,⟨222,7⟩,⟨⟨3718,85⟩,⟨-78,-18⟩,⟨-1252,-1732⟩⟩,⟨20,-56⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre0 : ∀ i, prepared (1 : Cb (⟨1,0⟩:G) ⟨39,31⟩) ⟨39,31⟩ ⟨-299744796,-65908604⟩ (picked vs0 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject0 : ∀ i j, Arrives (picked vs0 i).w (picked vs0 j) → i=j := by
  apply injectTags _ (⟨9,37,23⟩ : Place 41) (⟨32,21,12⟩ : Place 41) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc0 : ∀ i : Fin 25, (test left ⟨39,31⟩ ⟨-299744796,-65908604⟩ (picked vs0 i).w && test right ⟨39,31⟩ ⟨-299744796,-65908604⟩ (picked vs0 i).w) = true → i.val ∈ [] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny0 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨1,0⟩:G) ⟨39,31⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (1 : Cb (⟨1,0⟩:G) ⟨39,31⟩) ⟨39,31⟩ ⟨-299744796,-65908604⟩ := by
  apply noExit φ S _ _ _ vs0 [] inject0 pre0 loc0
  intro i hi
  simp at hi
end F44
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma done44 (clh : Squarefree ((⟨1,0⟩:G)*⟨39,31⟩) → Short ⟨1,0⟩ ⟨39,31⟩) : ¬ bad ⟨39,31⟩ := by
  have he : Squarefree (⟨1,0⟩:G) := (by exact IsUnit.squarefree (Zsqrtd.norm_eq_one_iff.mp (by decide)))
  have hf : Squarefree (⟨39,31⟩:G) := (sfTwo ⟨1,-1⟩ ⟨4,35⟩ (by decide) (cp (by decide)) (by decide) (sfTwo ⟨4,1⟩ ⟨3,8⟩ (by decide) (cp (by decide)) (by decide) (sfPrime (by decide))))
  have hp : IsCoprime (⟨1,0⟩:G) ⟨39,31⟩ := (cp (by decide))
  have hh := clh (squarefree_mul_iff.mpr ⟨hp.isRelPrime,he,hf⟩)
  obtain ⟨K,_,_,φ,S⟩ := construct (by decide) he hf hp
    (lower hh (mul_ne_zero he.ne_zero hf.ne_zero))
  apply splitCase (e:=⟨1,0⟩) (f:=⟨39,31⟩) _ ⟨1,0⟩ ⟨0,2⟩ (by decide) (by decide)
    (by unfold multiple;decide)
  · exact F44.deny0 φ S
  · right;left;unfold multiple;decide
namespace F45
def vs0 : List (Rep ⟨1,0⟩ ⟨49,9⟩) := [⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-1296,5229⟩,⟨156,140⟩,⟨-368,-1639⟩⟩,⟨-103,130⟩,⟨⟨-1296,5229⟩,⟨156,140⟩,⟨-368,-1639⟩⟩,⟨26,23⟩⟩,⟨⟨⟨378,-1029⟩,⟨25,-112⟩,⟨222,-308⟩⟩,⟨16,45⟩,⟨⟨378,-1029⟩,⟨25,-112⟩,⟨222,-308⟩⟩,⟨-4,23⟩⟩,⟨⟨⟨-1847,-670⟩,⟨46,196⟩,⟨570,-261⟩⟩,⟨32,15⟩,⟨⟨-1847,-670⟩,⟨46,196⟩,⟨570,-261⟩⟩,⟨0,-12⟩⟩,⟨⟨⟨-343,354⟩,⟨-14,-20⟩,⟨159,-5⟩⟩,⟨9,34⟩,⟨⟨-343,354⟩,⟨-14,-20⟩,⟨159,-5⟩⟩,⟨-5,12⟩⟩,⟨⟨⟨-1362,3615⟩,⟨-131,-31⟩,⟨784,-860⟩⟩,⟨2,33⟩,⟨⟨-1362,3615⟩,⟨-131,-31⟩,⟨784,-860⟩⟩,⟨-18,23⟩⟩,⟨⟨⟨0,-1⟩,⟨-3,-2⟩,⟨-12,5⟩⟩,⟨0,1⟩,⟨⟨0,-1⟩,⟨-3,-2⟩,⟨-12,5⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-645,260⟩,⟨-27,22⟩,⟨-128,-170⟩⟩,⟨65,4⟩,⟨⟨-645,260⟩,⟨-27,22⟩,⟨-128,-170⟩⟩,⟨1,-6⟩⟩,⟨⟨⟨-420,433⟩,⟨44,5⟩,⟨-55,-155⟩⟩,⟨-10,1⟩,⟨⟨-420,433⟩,⟨44,5⟩,⟨-55,-155⟩⟩,⟨4,6⟩⟩,⟨⟨⟨-613,-196⟩,⟨-18,15⟩,⟨219,118⟩⟩,⟨-13,60⟩,⟨⟨-613,-196⟩,⟨-18,15⟩,⟨219,118⟩⟩,⟨30,-13⟩⟩,⟨⟨⟨-60,165⟩,⟨12,-4⟩,⟨-32,-34⟩⟩,⟨-4,-5⟩,⟨⟨-60,165⟩,⟨12,-4⟩,⟨-32,-34⟩⟩,⟨-1,1⟩⟩,⟨⟨⟨2179,2274⟩,⟨78,259⟩,⟨-18,310⟩⟩,⟨89,-70⟩,⟨⟨2179,2274⟩,⟨78,259⟩,⟨-18,310⟩⟩,⟨-73,-3⟩⟩,⟨⟨⟨2338,1483⟩,⟨184,85⟩,⟨667,357⟩⟩,⟨-6,1⟩,⟨⟨2338,1483⟩,⟨184,85⟩,⟨667,357⟩⟩,⟨-1,2⟩⟩,⟨⟨⟨-2737,656⟩,⟨-267,-153⟩,⟨-54,-383⟩⟩,⟨-22,-93⟩,⟨⟨-2737,656⟩,⟨-267,-153⟩,⟨-54,-383⟩⟩,⟨4,25⟩⟩,⟨⟨⟨-532,-125⟩,⟨-67,-3⟩,⟨-194,-113⟩⟩,⟨13,-22⟩,⟨⟨-532,-125⟩,⟨-67,-3⟩,⟨-194,-113⟩⟩,⟨-12,-3⟩⟩,⟨⟨⟨-102,-11⟩,⟨-7,1⟩,⟨-30,1⟩⟩,⟨5,6⟩,⟨⟨-102,-11⟩,⟨-7,1⟩,⟨-30,1⟩⟩,⟨1,-6⟩⟩,⟨⟨⟨888,315⟩,⟨-64,-15⟩,⟨131,-412⟩⟩,⟨32,-13⟩,⟨⟨888,315⟩,⟨-64,-15⟩,⟨131,-412⟩⟩,⟨-1,12⟩⟩,⟨⟨⟨3928,-153⟩,⟨-208,589⟩,⟨-8,-2217⟩⟩,⟨-46,169⟩,⟨⟨3928,-153⟩,⟨-208,589⟩,⟨-8,-2217⟩⟩,⟨20,24⟩⟩,⟨⟨⟨-17632,-9713⟩,⟨-1493,-528⟩,⟨-5097,-1881⟩⟩,⟨54,-121⟩,⟨⟨-17632,-9713⟩,⟨-1493,-528⟩,⟨-5097,-1881⟩⟩,⟨-13,27⟩⟩,⟨⟨⟨-1338,5107⟩,⟨-261,-379⟩,⟨2059,-519⟩⟩,⟨-116,-69⟩,⟨⟨-1338,5107⟩,⟨-261,-379⟩,⟨2059,-519⟩⟩,⟨21,30⟩⟩,⟨⟨⟨281,1580⟩,⟨95,125⟩,⟨217,265⟩⟩,⟨-17,62⟩,⟨⟨281,1580⟩,⟨95,125⟩,⟨217,265⟩⟩,⟨29,-10⟩⟩,⟨⟨⟨604,2241⟩,⟨6,87⟩,⟨346,298⟩⟩,⟨34,-41⟩,⟨⟨604,2241⟩,⟨6,87⟩,⟨346,298⟩⟩,⟨4,-15⟩⟩,⟨⟨⟨-3090,4405⟩,⟨396,-78⟩,⟨-900,-1421⟩⟩,⟨-45,-38⟩,⟨⟨-3090,4405⟩,⟨396,-78⟩,⟨-900,-1421⟩⟩,⟨28,-10⟩⟩,⟨⟨⟨445,-104⟩,⟨-32,-70⟩,⟨-216,7⟩⟩,⟨-2,-53⟩,⟨⟨445,-104⟩,⟨-32,-70⟩,⟨-216,7⟩⟩,⟨18,5⟩⟩,⟨⟨⟨-2174,-855⟩,⟨121,-123⟩,⟨132,621⟩⟩,⟨-1,0⟩,⟨⟨-2174,-855⟩,⟨121,-123⟩,⟨132,621⟩⟩,⟨0,0⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre0 : ∀ i, prepared (1 : Cb (⟨1,0⟩:G) ⟨49,9⟩) ⟨49,9⟩ ⟨188787004,241971804⟩ (picked vs0 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject0 : ∀ i j, Arrives (picked vs0 i).w (picked vs0 j) → i=j := by
  apply injectTags _ (⟨9,2,24⟩ : Place 41) (⟨91,17,57⟩ : Place 101) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc0 : ∀ i : Fin 25, (test left ⟨49,9⟩ ⟨188787004,241971804⟩ (picked vs0 i).w && test right ⟨49,9⟩ ⟨188787004,241971804⟩ (picked vs0 i).w) = true → i.val ∈ [22] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut22 : Reject ⟨49,9⟩ ⟨188787004,241971804⟩ (3*(picked vs0 ⟨22,by decide⟩).t) (picked vs0 ⟨22,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨241971804,-188787004⟩ ⟨241971804,-188787004⟩ ⟨1,0⟩ _ ⟨⟨-134389583,-67463084⟩,⟨-8982310,82119175⟩,⟨-43885802,175915565⟩⟩ 166375
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨4,-1⟩:G)^5*(⟨8,-3⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨4,-1⟩:G)^5*(⟨8,-3⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=17) (n:=7) (j:=1395151488) (m:=(⟨4,-1⟩:G)^5) (by decide) (by decide) (by decide) ⟨4,-1⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨852,-168⟩ (by decide))) (loses (oddOk (p:=73) (n:=7) (j:=161292018378816) (m:=(⟨8,-3⟩:G)^5) (by decide) (by decide) (by decide) ⟨8,-3⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-4874,-4758⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨74,46⟩,⟨95,440⟩,⟨-131,154⟩⟩ ⟨⟨-43,85⟩,⟨-87,-467⟩,⟨-734,32⟩⟩ ⟨⟨-197,-676⟩,⟨-242,89⟩,⟨-208,-60⟩⟩ ⟨-93,-226⟩ ⟨483,-210⟩ ⟨-111,118⟩ (by decide +kernel))
  case hb => exact cpCert ⟨-232171987,21060724⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny0 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨1,0⟩:G) ⟨49,9⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (1 : Cb (⟨1,0⟩:G) ⟨49,9⟩) ⟨49,9⟩ ⟨188787004,241971804⟩ := by
  apply noExit φ S _ _ _ vs0 [22] inject0 pre0 loc0
  intro i hi
  simp at hi
  · obtain rfl : i = ⟨22,by decide⟩ := Fin.ext hi
    exact cut22
end F45
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma done45 (clh : Squarefree ((⟨1,0⟩:G)*⟨49,9⟩) → Short ⟨1,0⟩ ⟨49,9⟩) : ¬ bad ⟨49,9⟩ := by
  have he : Squarefree (⟨1,0⟩:G) := (by exact IsUnit.squarefree (Zsqrtd.norm_eq_one_iff.mp (by decide)))
  have hf : Squarefree (⟨49,9⟩:G) := (sfTwo ⟨1,-1⟩ ⟨20,29⟩ (by decide) (cp (by decide)) (by decide) (sfTwo ⟨4,-1⟩ ⟨3,8⟩ (by decide) (cp (by decide)) (by decide) (sfPrime (by decide))))
  have hp : IsCoprime (⟨1,0⟩:G) ⟨49,9⟩ := (cp (by decide))
  have hh := clh (squarefree_mul_iff.mpr ⟨hp.isRelPrime,he,hf⟩)
  obtain ⟨K,_,_,φ,S⟩ := construct (by decide) he hf hp
    (lower hh (mul_ne_zero he.ne_zero hf.ne_zero))
  apply splitCase (e:=⟨1,0⟩) (f:=⟨49,9⟩) _ ⟨1,0⟩ ⟨1,0⟩ (by decide) (by decide)
    (by unfold multiple;decide)
  · exact F45.deny0 φ S
  · right;left;unfold multiple;decide
namespace F46
def vs0 : List (Rep ⟨1,0⟩ ⟨45,23⟩) := [⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨5985,5768⟩,⟨514,345⟩,⟨2156,1613⟩⟩,⟨-9,134⟩,⟨⟨5985,5768⟩,⟨514,345⟩,⟨2156,1613⟩⟩,⟨-74,52⟩⟩,⟨⟨⟨757,-422⟩,⟨-18,17⟩,⟨-110,89⟩⟩,⟨-7,-30⟩,⟨⟨757,-422⟩,⟨-18,17⟩,⟨-110,89⟩⟩,⟨-8,12⟩⟩,⟨⟨⟨289,282⟩,⟨-9,-11⟩,⟨-46,-15⟩⟩,⟨-28,7⟩,⟨⟨289,282⟩,⟨-9,-11⟩,⟨-46,-15⟩⟩,⟨-17,-5⟩⟩,⟨⟨⟨2642,5899⟩,⟨-606,-8⟩,⟨984,-2273⟩⟩,⟨109,60⟩,⟨⟨2642,5899⟩,⟨-606,-8⟩,⟨984,-2273⟩⟩,⟨-12,40⟩⟩,⟨⟨⟨-860,-197⟩,⟨34,-61⟩,⟨117,234⟩⟩,⟨24,-5⟩,⟨⟨-860,-197⟩,⟨34,-61⟩,⟨117,234⟩⟩,⟨2,-1⟩⟩,⟨⟨⟨-145,-220⟩,⟨14,10⟩,⟨2,8⟩⟩,⟨7,12⟩,⟨⟨-145,-220⟩,⟨14,10⟩,⟨2,8⟩⟩,⟨0,4⟩⟩,⟨⟨⟨1312,1013⟩,⟨-12,-115⟩,⟨-346,219⟩⟩,⟨-28,-7⟩,⟨⟨1312,1013⟩,⟨-12,-115⟩,⟨-346,219⟩⟩,⟨-10,12⟩⟩,⟨⟨⟨13610,-33321⟩,⟨-2410,1188⟩,⟨7189,6590⟩⟩,⟨95,-92⟩,⟨⟨13610,-33321⟩,⟨-2410,1188⟩,⟨7189,6590⟩⟩,⟨-3,-36⟩⟩,⟨⟨⟨1392,-829⟩,⟨59,107⟩,⟨-414,-198⟩⟩,⟨-56,21⟩,⟨⟨1392,-829⟩,⟨59,107⟩,⟨-414,-198⟩⟩,⟨-13,-21⟩⟩,⟨⟨⟨571,-736⟩,⟨45,18⟩,⟨-151,35⟩⟩,⟨31,40⟩,⟨⟨571,-736⟩,⟨45,18⟩,⟨-151,35⟩⟩,⟨10,-13⟩⟩,⟨⟨⟨-367,-774⟩,⟨-15,74⟩,⟨265,-61⟩⟩,⟨21,34⟩,⟨⟨-367,-774⟩,⟨-15,74⟩,⟨265,-61⟩⟩,⟨-9,17⟩⟩,⟨⟨⟨3900,-587⟩,⟨272,-159⟩,⟨1130,-331⟩⟩,⟨56,-15⟩,⟨⟨3900,-587⟩,⟨272,-159⟩,⟨1130,-331⟩⟩,⟨47,26⟩⟩,⟨⟨⟨-2197,-312⟩,⟨-84,-42⟩,⟨-142,-35⟩⟩,⟨74,59⟩,⟨⟨-2197,-312⟩,⟨-84,-42⟩,⟨-142,-35⟩⟩,⟨-50,22⟩⟩,⟨⟨⟨9340,12717⟩,⟨115,-1156⟩,⟨-4124,1153⟩⟩,⟨28,-13⟩,⟨⟨9340,12717⟩,⟨115,-1156⟩,⟨-4124,1153⟩⟩,⟨9,11⟩⟩,⟨⟨⟨-1512,413⟩,⟨-55,75⟩,⟨-316,199⟩⟩,⟨-63,-10⟩,⟨⟨-1512,413⟩,⟨-55,75⟩,⟨-316,199⟩⟩,⟨7,27⟩⟩,⟨⟨⟨-1154,231⟩,⟨-127,-9⟩,⟨-566,140⟩⟩,⟨30,-7⟩,⟨⟨-1154,231⟩,⟨-127,-9⟩,⟨-566,140⟩⟩,⟨-19,-10⟩⟩,⟨⟨⟨7715,-238⟩,⟨-404,457⟩,⟨-1069,-2443⟩⟩,⟨-49,-186⟩,⟨⟨7715,-238⟩,⟨-404,457⟩,⟨-1069,-2443⟩⟩,⟨98,-53⟩⟩,⟨⟨⟨28007,-3132⟩,⟨2909,-2871⟩,⟨15669,-1141⟩⟩,⟨133,162⟩,⟨⟨28007,-3132⟩,⟨2909,-2871⟩,⟨15669,-1141⟩⟩,⟨-73,26⟩⟩,⟨⟨⟨-565,-246⟩,⟨-27,12⟩,⟨-117,-3⟩⟩,⟨-37,-18⟩,⟨⟨-565,-246⟩,⟨-27,12⟩,⟨-117,-3⟩⟩,⟨0,-6⟩⟩,⟨⟨⟨1689,374⟩,⟨-51,-107⟩,⟨-217,316⟩⟩,⟨2,3⟩,⟨⟨1689,374⟩,⟨-51,-107⟩,⟨-217,316⟩⟩,⟨0,-1⟩⟩,⟨⟨⟨112,-1059⟩,⟨-48,28⟩,⟨194,55⟩⟩,⟨-21,-34⟩,⟨⟨112,-1059⟩,⟨-48,28⟩,⟨194,55⟩⟩,⟨-9,16⟩⟩,⟨⟨⟨2530,999⟩,⟨-19,271⟩,⟨-1481,471⟩⟩,⟨140,-141⟩,⟨⟨2530,999⟩,⟨-19,271⟩,⟨-1481,471⟩⟩,⟨-109,-13⟩⟩,⟨⟨⟨-633,-2278⟩,⟨130,-42⟩,⟨-323,334⟩⟩,⟨34,-21⟩,⟨⟨-633,-2278⟩,⟨130,-42⟩,⟨-323,334⟩⟩,⟨11,9⟩⟩,⟨⟨⟨-1904,-1627⟩,⟨338,-26⟩,⟨262,1044⟩⟩,⟨-80,-133⟩,⟨⟨-1904,-1627⟩,⟨338,-26⟩,⟨262,1044⟩⟩,⟨27,-129⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre0 : ∀ i, prepared (1 : Cb (⟨1,0⟩:G) ⟨45,23⟩) ⟨45,23⟩ ⟨-234558900,231626468⟩ (picked vs0 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject0 : ∀ i j, Arrives (picked vs0 i).w (picked vs0 j) → i=j := by
  apply injectTags _ (⟨9,21,12⟩ : Place 41) (⟨32,25,5⟩ : Place 41) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc0 : ∀ i : Fin 25, (test left ⟨45,23⟩ ⟨-234558900,231626468⟩ (picked vs0 i).w && test right ⟨45,23⟩ ⟨-234558900,231626468⟩ (picked vs0 i).w) = true → i.val ∈ [] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny0 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨1,0⟩:G) ⟨45,23⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (1 : Cb (⟨1,0⟩:G) ⟨45,23⟩) ⟨45,23⟩ ⟨-234558900,231626468⟩ := by
  apply noExit φ S _ _ _ vs0 [] inject0 pre0 loc0
  intro i hi
  simp at hi
end F46
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma done46 (clh : Squarefree ((⟨1,0⟩:G)*⟨45,23⟩) → Short ⟨1,0⟩ ⟨45,23⟩) : ¬ bad ⟨45,23⟩ := by
  have he : Squarefree (⟨1,0⟩:G) := (by exact IsUnit.squarefree (Zsqrtd.norm_eq_one_iff.mp (by decide)))
  have hf : Squarefree (⟨45,23⟩:G) := (sfTwo ⟨1,-1⟩ ⟨11,34⟩ (by decide) (cp (by decide)) (by decide) (sfPrime (by decide)))
  have hp : IsCoprime (⟨1,0⟩:G) ⟨45,23⟩ := (cp (by decide))
  have hh := clh (squarefree_mul_iff.mpr ⟨hp.isRelPrime,he,hf⟩)
  obtain ⟨K,_,_,φ,S⟩ := construct (by decide) he hf hp
    (lower hh (mul_ne_zero he.ne_zero hf.ne_zero))
  apply splitCase (e:=⟨1,0⟩) (f:=⟨45,23⟩) _ ⟨1,0⟩ ⟨0,1⟩ (by decide) (by decide)
    (by unfold multiple;decide)
  · exact F46.deny0 φ S
  · right;left;unfold multiple;decide
namespace F47
def vs0 : List (Rep ⟨1,0⟩ ⟨51,9⟩) := [⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨43,-722⟩,⟨-3,37⟩,⟨278,-12⟩⟩,⟨23,-2⟩,⟨⟨43,-722⟩,⟨-3,37⟩,⟨278,-12⟩⟩,⟨10,3⟩⟩,⟨⟨⟨7786,9055⟩,⟨-91,494⟩,⟨464,4368⟩⟩,⟨14,115⟩,⟨⟨7786,9055⟩,⟨-91,494⟩,⟨464,4368⟩⟩,⟨-31,69⟩⟩,⟨⟨⟨-1873,-382⟩,⟨65,145⟩,⟨333,-266⟩⟩,⟨-74,5⟩,⟨⟨-1873,-382⟩,⟨65,145⟩,⟨333,-266⟩⟩,⟨48,22⟩⟩,⟨⟨⟨889,-20⟩,⟨-14,58⟩,⟨-115,-158⟩⟩,⟨-22,-17⟩,⟨⟨889,-20⟩,⟨-14,58⟩,⟨-115,-158⟩⟩,⟨3,2⟩⟩,⟨⟨⟨15786,-4723⟩,⟨-1199,-808⟩,⟨-1400,5044⟩⟩,⟨30,-191⟩,⟨⟨15786,-4723⟩,⟨-1199,-808⟩,⟨-1400,5044⟩⟩,⟨43,-18⟩⟩,⟨⟨⟨-4604,3657⟩,⟨-353,-37⟩,⟨-149,280⟩⟩,⟨49,-84⟩,⟨⟨-4604,3657⟩,⟨-353,-37⟩,⟨-149,280⟩⟩,⟨1,10⟩⟩,⟨⟨⟨243,142⟩,⟨36,0⟩,⟨123,79⟩⟩,⟨-9,14⟩,⟨⟨243,142⟩,⟨36,0⟩,⟨123,79⟩⟩,⟨-9,3⟩⟩,⟨⟨⟨-4,111⟩,⟨22,12⟩,⟨25,105⟩⟩,⟨20,9⟩,⟨⟨-4,111⟩,⟨22,12⟩,⟨25,105⟩⟩,⟨4,0⟩⟩,⟨⟨⟨-1008,1921⟩,⟨-34,134⟩,⟨-202,568⟩⟩,⟨24,-49⟩,⟨⟨-1008,1921⟩,⟨-34,134⟩,⟨-202,568⟩⟩,⟨49,-19⟩⟩,⟨⟨⟨-45092,-20555⟩,⟨-2562,61⟩,⟨-7094,-5047⟩⟩,⟨170,67⟩,⟨⟨-45092,-20555⟩,⟨-2562,61⟩,⟨-7094,-5047⟩⟩,⟨-47,91⟩⟩,⟨⟨⟨26615,6844⟩,⟨-736,-1829⟩,⟨-4778,5332⟩⟩,⟨-113,82⟩,⟨⟨26615,6844⟩,⟨-736,-1829⟩,⟨-4778,5332⟩⟩,⟨56,45⟩⟩,⟨⟨⟨-1295,540⟩,⟨22,100⟩,⟨44,-74⟩⟩,⟨-11,24⟩,⟨⟨-1295,540⟩,⟨22,100⟩,⟨44,-74⟩⟩,⟨-11,-4⟩⟩,⟨⟨⟨-1183,378⟩,⟨85,44⟩,⟨52,-384⟩⟩,⟨-7,0⟩,⟨⟨-1183,378⟩,⟨85,44⟩,⟨52,-384⟩⟩,⟨-2,2⟩⟩,⟨⟨⟨-36230,-4185⟩,⟨1212,-2252⟩,⟨4770,8672⟩⟩,⟨10,-51⟩,⟨⟨-36230,-4185⟩,⟨1212,-2252⟩,⟨4770,8672⟩⟩,⟨-16,0⟩⟩,⟨⟨⟨390,-493⟩,⟨23,-123⟩,⟨-182,-324⟩⟩,⟨-42,37⟩,⟨⟨390,-493⟩,⟨23,-123⟩,⟨-182,-324⟩⟩,⟨-16,10⟩⟩,⟨⟨⟨160,323⟩,⟨13,-14⟩,⟨-75,16⟩⟩,⟨2,23⟩,⟨⟨160,323⟩,⟨13,-14⟩,⟨-75,16⟩⟩,⟨10,-16⟩⟩,⟨⟨⟨-956,599⟩,⟨-23,26⟩,⟨-136,327⟩⟩,⟨14,-61⟩,⟨⟨-956,599⟩,⟨-23,26⟩,⟨-136,327⟩⟩,⟨17,21⟩⟩,⟨⟨⟨-2139,-4990⟩,⟨388,10⟩,⟨-811,1257⟩⟩,⟨-39,46⟩,⟨⟨-2139,-4990⟩,⟨388,10⟩,⟨-811,1257⟩⟩,⟨-11,8⟩⟩,⟨⟨⟨-37,322⟩,⟨22,-8⟩,⟨-78,-61⟩⟩,⟨-2,13⟩,⟨⟨-37,322⟩,⟨22,-8⟩,⟨-78,-61⟩⟩,⟨-2,2⟩⟩,⟨⟨⟨196,837⟩,⟨14,47⟩,⟨62,157⟩⟩,⟨-20,33⟩,⟨⟨196,837⟩,⟨14,47⟩,⟨62,157⟩⟩,⟨15,1⟩⟩,⟨⟨⟨1115,-1850⟩,⟨-185,68⟩,⟨406,666⟩⟩,⟨31,-56⟩,⟨⟨1115,-1850⟩,⟨-185,68⟩,⟨406,666⟩⟩,⟨-22,16⟩⟩,⟨⟨⟨436,-1053⟩,⟨-78,18⟩,⟨185,218⟩⟩,⟨-11,-24⟩,⟨⟨436,-1053⟩,⟨-78,18⟩,⟨185,218⟩⟩,⟨3,-9⟩⟩,⟨⟨⟨-1872,-437⟩,⟨80,132⟩,⟨244,-427⟩⟩,⟨21,-34⟩,⟨⟨-1872,-437⟩,⟨80,132⟩,⟨244,-427⟩⟩,⟨0,14⟩⟩,⟨⟨⟨1147,924⟩,⟨-147,72⟩,⟨-110,-527⟩⟩,⟨49,24⟩,⟨⟨1147,924⟩,⟨-147,72⟩,⟨-110,-527⟩⟩,⟨-1,-12⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre0 : ∀ i, prepared (1 : Cb (⟨1,0⟩:G) ⟨51,9⟩) ⟨51,9⟩ ⟨239250996,285531804⟩ (picked vs0 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject0 : ∀ i j, Arrives (picked vs0 i).w (picked vs0 j) → i=j := by
  apply injectTags _ (⟨11,36,55⟩ : Place 61) (⟨11,41,23⟩ : Place 61) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc0 : ∀ i : Fin 25, (test left ⟨51,9⟩ ⟨239250996,285531804⟩ (picked vs0 i).w && test right ⟨51,9⟩ ⟨239250996,285531804⟩ (picked vs0 i).w) = true → i.val ∈ [17] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut17 : Reject ⟨51,9⟩ ⟨239250996,285531804⟩ (3*(picked vs0 ⟨17,by decide⟩).t) (picked vs0 ⟨17,by decide⟩).w := by
  apply loseThree _ _ ⟨14,-61⟩ _ (offThree ⟨17,3⟩ (by decide) (cp (by decide))) (by decide +kernel) (by decide)
  apply rejectLarge _ _ _ ⟨285531804,-239250996⟩ ⟨285531804,-239250996⟩ ⟨1,0⟩ _ ⟨⟨138614821,54027948⟩,⟨-137645936,48187476⟩,⟨58926136,-6920819⟩⟩ 37779
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨3,0⟩:G)^5*(⟨10,-7⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨3,0⟩:G)^5*(⟨10,-7⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=3) (n:=7) (j:=1312) (m:=(⟨3,0⟩:G)^5) (by decide) (by decide) (by decide) ⟨3,0⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨91,91⟩ (by decide))) (loses (oddOk (p:=149) (n:=7) (j:=48587006549825760) (m:=(⟨10,-7⟩:G)^5) (by decide) (by decide) (by decide) ⟨10,-7⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨58555,-2253⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨68,-271⟩,⟨107,654⟩,⟨99,-8⟩⟩ ⟨⟨93,-478⟩,⟨-260,-268⟩,⟨-346,153⟩⟩ ⟨⟨93,7⟩,⟨199,97⟩,⟨-723,385⟩⟩ ⟨173,-275⟩ ⟨184,65⟩ ⟨-174,-41⟩ (by decide +kernel))
  case hb => exact cpCert ⟨-237636979,-33428284⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny0 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨1,0⟩:G) ⟨51,9⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (1 : Cb (⟨1,0⟩:G) ⟨51,9⟩) ⟨51,9⟩ ⟨239250996,285531804⟩ := by
  apply noExit φ S _ _ _ vs0 [17] inject0 pre0 loc0
  intro i hi
  simp at hi
  · obtain rfl : i = ⟨17,by decide⟩ := Fin.ext hi
    exact cut17
end F47
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma done47 (clh : Squarefree ((⟨1,0⟩:G)*⟨51,9⟩) → Short ⟨1,0⟩ ⟨51,9⟩) : ¬ bad ⟨51,9⟩ := by
  have he : Squarefree (⟨1,0⟩:G) := (by exact IsUnit.squarefree (Zsqrtd.norm_eq_one_iff.mp (by decide)))
  have hf : Squarefree (⟨51,9⟩:G) := (sfTwo ⟨1,-1⟩ ⟨21,30⟩ (by decide) (cp (by decide)) (by decide) (sfTwo ⟨10,-7⟩ ⟨0,3⟩ (by decide) (cp (by decide)) (by decide) (inertSF 3 ⟨0,1⟩ (by decide) (by decide) (by decide) (by decide))))
  have hp : IsCoprime (⟨1,0⟩:G) ⟨51,9⟩ := (cp (by decide))
  have hh := clh (squarefree_mul_iff.mpr ⟨hp.isRelPrime,he,hf⟩)
  obtain ⟨K,_,_,φ,S⟩ := construct (by decide) he hf hp
    (lower hh (mul_ne_zero he.ne_zero hf.ne_zero))
  apply splitCase (e:=⟨1,0⟩) (f:=⟨51,9⟩) _ ⟨1,0⟩ ⟨0,0⟩ (by decide) (by decide)
    (by unfold multiple;decide)
  · exact F47.deny0 φ S
  · left;exact divCert (by decide)
end ST.Cb
