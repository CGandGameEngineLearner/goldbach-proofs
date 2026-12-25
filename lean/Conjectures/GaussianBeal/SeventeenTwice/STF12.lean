import Mathlib
import Conjectures.GaussianBeal.SeventeenTwice.STLocal
namespace ST.Cb
open NumberField
namespace F127
def vs0 : List (Rep ⟨2,1⟩ ⟨9,-11⟩) := [⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨260,-227⟩,⟨-2,-33⟩,⟨18,25⟩⟩,⟨-6,5⟩,⟨⟨260,-227⟩,⟨-2,-33⟩,⟨18,25⟩⟩,⟨-1,1⟩⟩,⟨⟨⟨13808,-1437⟩,⟨662,-2071⟩,⟨-1715,1150⟩⟩,⟨46,-141⟩,⟨⟨13808,-1437⟩,⟨662,-2071⟩,⟨-1715,1150⟩⟩,⟨52,21⟩⟩,⟨⟨⟨-420,429⟩,⟨50,-13⟩,⟨71,-131⟩⟩,⟨-20,51⟩,⟨⟨-420,429⟩,⟨50,-13⟩,⟨71,-131⟩⟩,⟨5,26⟩⟩,⟨⟨⟨188,-139⟩,⟨-5,-82⟩,⟨-103,24⟩⟩,⟨-14,-25⟩,⟨⟨188,-139⟩,⟨-5,-82⟩,⟨-103,24⟩⟩,⟨6,-16⟩⟩,⟨⟨⟨-6537,-92⟩,⟨162,988⟩,⟨1163,-1019⟩⟩,⟨87,-148⟩,⟨⟨-6537,-92⟩,⟨162,988⟩,⟨1163,-1019⟩⟩,⟨65,-63⟩⟩,⟨⟨⟨-324,285⟩,⟨-54,16⟩,⟨-77,70⟩⟩,⟨1,0⟩,⟨⟨-324,285⟩,⟨-54,16⟩,⟨-77,70⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-786,-455⟩,⟨130,85⟩,⟨-94,70⟩⟩,⟨-10,-7⟩,⟨⟨-786,-455⟩,⟨130,85⟩,⟨-94,70⟩⟩,⟨-3,-4⟩⟩,⟨⟨⟨58,-137⟩,⟨9,-74⟩,⟨-6,166⟩⟩,⟨12,-43⟩,⟨⟨58,-137⟩,⟨9,-74⟩,⟨-6,166⟩⟩,⟨-13,0⟩⟩,⟨⟨⟨-556,-471⟩,⟨-51,61⟩,⟨160,-67⟩⟩,⟨-3,-32⟩,⟨⟨-556,-471⟩,⟨-51,61⟩,⟨160,-67⟩⟩,⟨-8,17⟩⟩,⟨⟨⟨-32,-2687⟩,⟨-448,1265⟩,⟨-248,-1829⟩⟩,⟨90,41⟩,⟨⟨-32,-2687⟩,⟨-448,1265⟩,⟨-248,-1829⟩⟩,⟨13,0⟩⟩,⟨⟨⟨-137,308⟩,⟨-48,9⟩,⟨-59,100⟩⟩,⟨-3,-28⟩,⟨⟨-137,308⟩,⟨-48,9⟩,⟨-59,100⟩⟩,⟨3,-12⟩⟩,⟨⟨⟨-165,-982⟩,⟨100,34⟩,⟨-152,250⟩⟩,⟨35,18⟩,⟨⟨-165,-982⟩,⟨100,34⟩,⟨-152,250⟩⟩,⟨7,12⟩⟩,⟨⟨⟨-321,746⟩,⟨98,25⟩,⟨-135,-152⟩⟩,⟨-7,10⟩,⟨⟨-321,746⟩,⟨98,25⟩,⟨-135,-152⟩⟩,⟨7,-1⟩⟩,⟨⟨⟨23,2846⟩,⟨-248,-309⟩,⟨566,-281⟩⟩,⟨59,44⟩,⟨⟨23,2846⟩,⟨-248,-309⟩,⟨566,-281⟩⟩,⟨22,46⟩⟩,⟨⟨⟨230,193⟩,⟨-21,-91⟩,⟨52,89⟩⟩,⟨-11,10⟩,⟨⟨230,193⟩,⟨-21,-91⟩,⟨52,89⟩⟩,⟨-11,-2⟩⟩,⟨⟨⟨2571,3204⟩,⟨-467,-211⟩,⟨274,-1056⟩⟩,⟨-77,-72⟩,⟨⟨2571,3204⟩,⟨-467,-211⟩,⟨274,-1056⟩⟩,⟨12,78⟩⟩,⟨⟨⟨2348,105⟩,⟨-14,-306⟩,⟨-299,487⟩⟩,⟨-16,-9⟩,⟨⟨2348,105⟩,⟨-14,-306⟩,⟨-299,487⟩⟩,⟨-6,-8⟩⟩,⟨⟨⟨1405,-12512⟩,⟨857,-1123⟩,⟨13,-2595⟩⟩,⟨39,-50⟩,⟨⟨1405,-12512⟩,⟨857,-1123⟩,⟨13,-2595⟩⟩,⟨6,-20⟩⟩,⟨⟨⟨-56,-289⟩,⟨-7,21⟩,⟨89,-34⟩⟩,⟨-7,20⟩,⟨⟨-56,-289⟩,⟨-7,21⟩,⟨89,-34⟩⟩,⟨6,1⟩⟩,⟨⟨⟨203,0⟩,⟨-8,-7⟩,⟨-30,6⟩⟩,⟨-5,-6⟩,⟨⟨203,0⟩,⟨-8,-7⟩,⟨-30,6⟩⟩,⟨-4,1⟩⟩,⟨⟨⟨202,-1067⟩,⟨82,-113⟩,⟨48,-256⟩⟩,⟨2,13⟩,⟨⟨202,-1067⟩,⟨82,-113⟩,⟨48,-256⟩⟩,⟨0,-5⟩⟩,⟨⟨⟨-164,-115⟩,⟨8,-8⟩,⟨-19,18⟩⟩,⟨-15,-8⟩,⟨⟨-164,-115⟩,⟨8,-8⟩,⟨-19,18⟩⟩,⟨1,-1⟩⟩,⟨⟨⟨-956,-307⟩,⟨212,-139⟩,⟨297,172⟩⟩,⟨14,41⟩,⟨⟨-956,-307⟩,⟨212,-139⟩,⟨297,172⟩⟩,⟨13,-34⟩⟩,⟨⟨⟨805,162⟩,⟨-98,43⟩,⟨-66,-187⟩⟩,⟨1,0⟩,⟨⟨805,162⟩,⟨-98,43⟩,⟨-66,-187⟩⟩,⟨0,0⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre0 : ∀ i, prepared (1 : Cb (⟨2,1⟩:G) ⟨9,-11⟩) ⟨71,3⟩ ⟨3164277844,2531674892⟩ (picked vs0 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject0 : ∀ i j, Arrives (picked vs0 i).w (picked vs0 j) → i=j := by
  apply injectTags _ (⟨9,24,10⟩ : Place 41) (⟨32,13,27⟩ : Place 41) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc0 : ∀ i : Fin 25, (test left ⟨71,3⟩ ⟨3164277844,2531674892⟩ (picked vs0 i).w && test right ⟨71,3⟩ ⟨3164277844,2531674892⟩ (picked vs0 i).w) = true → i.val ∈ [] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny0 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨2,1⟩:G) ⟨9,-11⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (1 : Cb (⟨2,1⟩:G) ⟨9,-11⟩) ⟨71,3⟩ ⟨3164277844,2531674892⟩ := by
  apply noExit φ S _ _ _ vs0 [] inject0 pre0 loc0
  intro i hi
  simp at hi
end F127
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma done127 (clh : Squarefree ((⟨2,1⟩:G)*⟨9,-11⟩) → Short ⟨2,1⟩ ⟨9,-11⟩) : ¬ bad ⟨71,3⟩ := by
  have he : Squarefree (⟨2,1⟩:G) := (sfPrime (by decide))
  have hf : Squarefree (⟨9,-11⟩:G) := (sfTwo ⟨1,-1⟩ ⟨10,-1⟩ (by decide) (cp (by decide)) (by decide) (sfPrime (by decide)))
  have hp : IsCoprime (⟨2,1⟩:G) ⟨9,-11⟩ := (cp (by decide))
  have hh := clh (squarefree_mul_iff.mpr ⟨hp.isRelPrime,he,hf⟩)
  obtain ⟨K,_,_,φ,S⟩ := construct (by decide) he hf hp
    (lower hh (mul_ne_zero he.ne_zero hf.ne_zero))
  apply splitCase (e:=⟨2,1⟩) (f:=⟨9,-11⟩) _ ⟨2,1⟩ ⟨2,0⟩ (by decide) (by decide)
    (by unfold multiple;decide)
  · exact F127.deny0 φ S
  · right;left;unfold multiple;decide
namespace F128
def vs0 : List (Rep ⟨1,0⟩ ⟨65,29⟩) := [⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-1418,3365⟩,⟨87,-232⟩,⟨1653,606⟩⟩,⟨-86,11⟩,⟨⟨-1418,3365⟩,⟨87,-232⟩,⟨1653,606⟩⟩,⟨51,19⟩⟩,⟨⟨⟨98,351⟩,⟨14,33⟩,⟨76,114⟩⟩,⟨-2,-33⟩,⟨⟨98,351⟩,⟨14,33⟩,⟨76,114⟩⟩,⟨7,2⟩⟩,⟨⟨⟨-6347,-3834⟩,⟨108,-153⟩,⟨-540,-2469⟩⟩,⟨-125,108⟩,⟨⟨-6347,-3834⟩,⟨108,-153⟩,⟨-540,-2469⟩⟩,⟨15,-70⟩⟩,⟨⟨⟨49252,-6929⟩,⟨-365,2813⟩,⟨-8477,-8682⟩⟩,⟨-11,-84⟩,⟨⟨49252,-6929⟩,⟨-365,2813⟩,⟨-8477,-8682⟩⟩,⟨-41,-18⟩⟩,⟨⟨⟨2552,-2837⟩,⟨-210,1⟩,⟨348,881⟩⟩,⟨16,-1⟩,⟨⟨2552,-2837⟩,⟨-210,1⟩,⟨348,881⟩⟩,⟨10,5⟩⟩,⟨⟨⟨-393,-800⟩,⟨-20,-5⟩,⟨200,210⟩⟩,⟨3,-10⟩,⟨⟨-393,-800⟩,⟨-20,-5⟩,⟨200,210⟩⟩,⟨-4,2⟩⟩,⟨⟨⟨588,777⟩,⟨-9,50⟩,⟨138,349⟩⟩,⟨60,31⟩,⟨⟨588,777⟩,⟨-9,50⟩,⟨138,349⟩⟩,⟨-20,-22⟩⟩,⟨⟨⟨-5638,-2805⟩,⟨-362,-67⟩,⟨-1441,-487⟩⟩,⟨-2,13⟩,⟨⟨-5638,-2805⟩,⟨-362,-67⟩,⟨-1441,-487⟩⟩,⟨-3,3⟩⟩,⟨⟨⟨-13611,-10344⟩,⟨-1178,-430⟩,⟨-4475,-1444⟩⟩,⟨-86,141⟩,⟨⟨-13611,-10344⟩,⟨-1178,-430⟩,⟨-4475,-1444⟩⟩,⟨-65,-46⟩⟩,⟨⟨⟨-1440,5979⟩,⟨330,-191⟩,⟨-1390,-786⟩⟩,⟨-42,-95⟩,⟨⟨-1440,5979⟩,⟨330,-191⟩,⟨-1390,-786⟩⟩,⟨9,-31⟩⟩,⟨⟨⟨-293,310⟩,⟨-8,24⟩,⟨-61,101⟩⟩,⟨15,-2⟩,⟨⟨-293,310⟩,⟨-8,24⟩,⟨-61,101⟩⟩,⟨2,-6⟩⟩,⟨⟨⟨-4,13⟩,⟨-2,-2⟩,⟨8,6⟩⟩,⟨4,-5⟩,⟨⟨-4,13⟩,⟨-2,-2⟩,⟨8,6⟩⟩,⟨-3,-2⟩⟩,⟨⟨⟨-12924,-32831⟩,⟨-1047,-1682⟩,⟨-4109,-7764⟩⟩,⟨146,209⟩,⟨⟨-12924,-32831⟩,⟨-1047,-1682⟩,⟨-4109,-7764⟩⟩,⟨74,-153⟩⟩,⟨⟨⟨1724,1259⟩,⟨-15,-113⟩,⟨-472,273⟩⟩,⟨-29,-44⟩,⟨⟨1724,1259⟩,⟨-15,-113⟩,⟨-472,273⟩⟩,⟨24,2⟩⟩,⟨⟨⟨1929,-5950⟩,⟨337,157⟩,⟨-1545,477⟩⟩,⟨59,96⟩,⟨⟨1929,-5950⟩,⟨337,157⟩,⟨-1545,477⟩⟩,⟨19,-1⟩⟩,⟨⟨⟨3016,-4755⟩,⟨228,245⟩,⟨-1349,122⟩⟩,⟨34,35⟩,⟨⟨3016,-4755⟩,⟨228,245⟩,⟨-1349,122⟩⟩,⟨4,-23⟩⟩,⟨⟨⟨6691,-2888⟩,⟨62,421⟩,⟨-1537,-896⟩⟩,⟨-39,-46⟩,⟨⟨6691,-2888⟩,⟨62,421⟩,⟨-1537,-896⟩⟩,⟨16,-40⟩⟩,⟨⟨⟨-62462,25249⟩,⟨-638,-4947⟩,⟨14815,12322⟩⟩,⟨412,263⟩,⟨⟨-62462,25249⟩,⟨-638,-4947⟩,⟨14815,12322⟩⟩,⟨-8,-221⟩⟩,⟨⟨⟨-498,269⟩,⟨-12,-16⟩,⟨153,-4⟩⟩,⟨-25,12⟩,⟨⟨-498,269⟩,⟨-12,-16⟩,⟨153,-4⟩⟩,⟨5,9⟩⟩,⟨⟨⟨-28,-2663⟩,⟨87,-154⟩,⟨42,-210⟩⟩,⟨96,-31⟩,⟨⟨-28,-2663⟩,⟨87,-154⟩,⟨42,-210⟩⟩,⟨23,16⟩⟩,⟨⟨⟨13838,8099⟩,⟨90,-384⟩,⟨-4158,25⟩⟩,⟨35,-152⟩,⟨⟨13838,8099⟩,⟨90,-384⟩,⟨-4158,25⟩⟩,⟨87,35⟩⟩,⟨⟨⟨-251,2116⟩,⟨-121,-44⟩,⟨461,-261⟩⟩,⟨-1,26⟩,⟨⟨-251,2116⟩,⟨-121,-44⟩,⟨461,-261⟩⟩,⟨9,-7⟩⟩,⟨⟨⟨-2435,502⟩,⟨-70,-141⟩,⟨325,103⟩⟩,⟨-25,-24⟩,⟨⟨-2435,502⟩,⟨-70,-141⟩,⟨325,103⟩⟩,⟨-11,-4⟩⟩,⟨⟨⟨-26,633⟩,⟨-43,-94⟩,⟨30,250⟩⟩,⟨74,1⟩,⟨⟨-26,633⟩,⟨-43,-94⟩,⟨30,250⟩⟩,⟨2,28⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre0 : ∀ i, prepared (1 : Cb (⟨1,0⟩:G) ⟨65,29⟩) ⟨65,29⟩ ⟨-919439300,1578416524⟩ (picked vs0 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject0 : ∀ i j, Arrives (picked vs0 i).w (picked vs0 j) → i=j := by
  apply injectTags _ (⟨32,40,32⟩ : Place 41) (⟨10,56,37⟩ : Place 101) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc0 : ∀ i : Fin 25, (test left ⟨65,29⟩ ⟨-919439300,1578416524⟩ (picked vs0 i).w && test right ⟨65,29⟩ ⟨-919439300,1578416524⟩ (picked vs0 i).w) = true → i.val ∈ [14, 22] := by decide +kernel
def vs1 : List (Rep ⟨1,0⟩ ⟨65,29⟩) := [⟨⟨⟨91816,49889⟩,⟨-1585,-5799⟩,⟨-18873,15082⟩⟩,⟨57,270⟩,⟨⟨-1,0⟩,⟨-1,0⟩,⟨0,0⟩⟩,⟨28,51⟩⟩,⟨⟨⟨4094,771⟩,⟨523,-272⟩,⟨549,-1496⟩⟩,⟨-144,-141⟩,⟨⟨-1,-1⟩,⟨-1,0⟩,⟨0,0⟩⟩,⟨80,99⟩⟩,⟨⟨⟨-21848,-49295⟩,⟨-1461,9⟩,⟨2499,2107⟩⟩,⟨-570,-411⟩,⟨⟨0,-1⟩,⟨-1,0⟩,⟨0,0⟩⟩,⟨-327,166⟩⟩,⟨⟨⟨3793,-16178⟩,⟨851,372⟩,⟨-3694,2201⟩⟩,⟨33,168⟩,⟨⟨0,-1⟩,⟨1,-1⟩,⟨0,0⟩⟩,⟨48,-1⟩⟩,⟨⟨⟨-21810,1491⟩,⟨1010,843⟩,⟨1502,-5132⟩⟩,⟨-54,-21⟩,⟨⟨0,0⟩,⟨-1,-1⟩,⟨0,0⟩⟩,⟨14,18⟩⟩,⟨⟨⟨30658,24645⟩,⟨2352,-1257⟩,⟨-1540,10241⟩⟩,⟨354,729⟩,⟨⟨1,1⟩,⟨1,-1⟩,⟨0,0⟩⟩,⟨160,-288⟩⟩,⟨⟨⟨-17047,47932⟩,⟨428,1567⟩,⟨1676,2414⟩⟩,⟨657,-42⟩,⟨⟨1,0⟩,⟨1,-1⟩,⟨0,0⟩⟩,⟨-298,-288⟩⟩,⟨⟨⟨-2125,-8760⟩,⟨862,-436⟩,⟨2422,503⟩⟩,⟨-318,177⟩,⟨⟨-1,-1⟩,⟨1,1⟩,⟨0,0⟩⟩,⟨24,-31⟩⟩,⟨⟨⟨110206,-89877⟩,⟨5005,-6456⟩,⟨25494,-23546⟩⟩,⟨258,-453⟩,⟨⟨1,1⟩,⟨-1,0⟩,⟨0,0⟩⟩,⟨204,119⟩⟩,⟨⟨⟨67195,17566⟩,⟨-2106,-3451⟩,⟨-10024,13461⟩⟩,⟨-45,-66⟩,⟨⟨0,-1⟩,⟨0,-1⟩,⟨0,0⟩⟩,⟨35,-21⟩⟩,⟨⟨⟨1380,46351⟩,⟨-77,1076⟩,⟨-3650,8256⟩⟩,⟨-66,-531⟩,⟨⟨-1,1⟩,⟨0,1⟩,⟨0,0⟩⟩,⟨-314,255⟩⟩,⟨⟨⟨1333,-6258⟩,⟨-397,220⟩,⟨1646,883⟩⟩,⟨57,-60⟩,⟨⟨1,1⟩,⟨-1,-1⟩,⟨0,0⟩⟩,⟨-3,-28⟩⟩,⟨⟨⟨-13545,512⟩,⟨-842,301⟩,⟨-3536,1000⟩⟩,⟨105,-132⟩,⟨⟨1,-1⟩,⟨-1,1⟩,⟨0,0⟩⟩,⟨-30,-83⟩⟩,⟨⟨⟨2044,-631⟩,⟨76,98⟩,⟨-581,-296⟩⟩,⟨45,-84⟩,⟨⟨-1,0⟩,⟨-1,1⟩,⟨0,0⟩⟩,⟨17,-27⟩⟩,⟨⟨⟨-7940,2677⟩,⟨-481,133⟩,⟨-2481,798⟩⟩,⟨-51,-30⟩,⟨⟨0,-1⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨-6,-35⟩⟩,⟨⟨⟨-52610,-20431⟩,⟨1865,-2633⟩,⟨3688,13004⟩⟩,⟨-30,-81⟩,⟨⟨-1,0⟩,⟨1,1⟩,⟨0,0⟩⟩,⟨1,-9⟩⟩,⟨⟨⟨-4379,-7346⟩,⟨173,246⟩,⟨716,527⟩⟩,⟨105,-48⟩,⟨⟨0,-1⟩,⟨1,-1⟩,⟨0,0⟩⟩,⟨-36,47⟩⟩,⟨⟨⟨22253,14036⟩,⟨1429,447⟩,⟨5875,2494⟩⟩,⟨-132,-87⟩,⟨⟨0,1⟩,⟨-1,1⟩,⟨0,0⟩⟩,⟨18,95⟩⟩,⟨⟨⟨-60953,30742⟩,⟨-2955,2955⟩,⟨-14508,9922⟩⟩,⟨15,282⟩,⟨⟨0,-1⟩,⟨-1,0⟩,⟨0,0⟩⟩,⟨150,-191⟩⟩,⟨⟨⟨-347012,62819⟩,⟨3187,-33193⟩,⟨48538,107689⟩⟩,⟨-369,204⟩,⟨⟨-1,0⟩,⟨-1,1⟩,⟨0,0⟩⟩,⟨-91,-132⟩⟩,⟨⟨⟨756876,279771⟩,⟨-20340,-42319⟩,⟨-133366,143216⟩⟩,⟨-264,711⟩,⟨⟨0,0⟩,⟨1,-1⟩,⟨0,0⟩⟩,⟨-203,-45⟩⟩,⟨⟨⟨-259,6960⟩,⟨-103,-166⟩,⟨209,-950⟩⟩,⟨-39,-114⟩,⟨⟨-1,-1⟩,⟨-1,-1⟩,⟨0,0⟩⟩,⟨-36,25⟩⟩,⟨⟨⟨-541,-314⟩,⟨237,-373⟩,⟨1777,503⟩⟩,⟨-147,48⟩,⟨⟨1,0⟩,⟨1,1⟩,⟨0,0⟩⟩,⟨-18,79⟩⟩,⟨⟨⟨-27500,65847⟩,⟨3105,-1989⟩,⟨-15226,-10693⟩⟩,⟨255,-72⟩,⟨⟨1,1⟩,⟨1,-1⟩,⟨0,0⟩⟩,⟨-86,-36⟩⟩,⟨⟨⟨-88074,29575⟩,⟨-548,-5662⟩,⟨18898,13557⟩⟩,⟨-201,180⟩,⟨⟨-1,1⟩,⟨0,1⟩,⟨0,0⟩⟩,⟨55,132⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre1 : ∀ i, prepared (obj ⟨1,0⟩ ⟨65,29⟩ ⟨2,1⟩ ⟨-919439300,1578416524⟩) ⟨65,29⟩ ⟨-919439300,1578416524⟩ (picked vs1 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject1 : ∀ i j, Arrives (picked vs1 i).w (picked vs1 j) → i=j := by
  apply injectTags _ (⟨32,40,32⟩ : Place 41) (⟨10,56,37⟩ : Place 101) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc1 : ∀ i : Fin 25, (test left ⟨65,29⟩ ⟨-919439300,1578416524⟩ (picked vs1 i).w && test right ⟨65,29⟩ ⟨-919439300,1578416524⟩ (picked vs1 i).w) = true → i.val ∈ [20] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut14 : Reject ⟨65,29⟩ ⟨-919439300,1578416524⟩ (3*(picked vs0 ⟨14,by decide⟩).t) (picked vs0 ⟨14,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨1578416524,919439300⟩ ⟨1578416524,919439300⟩ ⟨1,0⟩ _ ⟨⟨1044259041,-128742024⟩,⟨-810818517,-375397944⟩,⟨627475384,78584339⟩⟩ 101534
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨4,1⟩:G)^5*(⟨10,-7⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨4,1⟩:G)^5*(⟨10,-7⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=17) (n:=7) (j:=1395151488) (m:=(⟨4,1⟩:G)^5) (by decide) (by decide) (by decide) ⟨4,1⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-168,852⟩ (by decide))) (loses (oddOk (p:=149) (n:=7) (j:=48587006549825760) (m:=(⟨10,-7⟩:G)^5) (by decide) (by decide) (by decide) ⟨10,-7⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨150549,138899⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨957,238⟩,⟨-509,-302⟩,⟨-276,202⟩⟩ ⟨⟨136,-530⟩,⟨248,-337⟩,⟨-961,168⟩⟩ ⟨⟨270,964⟩,⟨-170,719⟩,⟨-975,-252⟩⟩ ⟨723,1⟩ ⟨-511,69⟩ ⟨165,42⟩ (by decide +kernel))
  case hb => exact cpCert ⟨-220297007,222239112⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut22 : Reject ⟨65,29⟩ ⟨-919439300,1578416524⟩ (3*(picked vs0 ⟨22,by decide⟩).t) (picked vs0 ⟨22,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨1578416524,919439300⟩ ⟨1578416524,919439300⟩ ⟨1,0⟩ _ ⟨⟨-677653583,-609910826⟩,⟨171314087,-396266494⟩,⟨-368736448,-281112310⟩⟩ 84725
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨4,1⟩:G)^5*(⟨10,-7⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨4,1⟩:G)^5*(⟨10,-7⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=17) (n:=7) (j:=1395151488) (m:=(⟨4,1⟩:G)^5) (by decide) (by decide) (by decide) ⟨4,1⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-168,852⟩ (by decide))) (loses (oddOk (p:=149) (n:=7) (j:=48587006549825760) (m:=(⟨10,-7⟩:G)^5) (by decide) (by decide) (by decide) ⟨10,-7⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨150549,138899⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨430,38⟩,⟨356,-292⟩,⟨847,-251⟩⟩ ⟨⟨-703,-927⟩,⟨-25,25⟩,⟨-84,291⟩⟩ ⟨⟨8,317⟩,⟨416,1215⟩,⟨543,-828⟩⟩ ⟨-506,-101⟩ ⟨286,459⟩ ⟨139,-96⟩ (by decide +kernel))
  case hb => exact cpCert ⟨164348833,-200414032⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut45 : Reject ⟨65,29⟩ ⟨-919439300,1578416524⟩ (3*(picked vs1 ⟨20,by decide⟩).t) (picked vs1 ⟨20,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨1578416524,919439300⟩ ⟨1578416524,919439300⟩ ⟨1,0⟩ _ ⟨⟨791727198,-329526779⟩,⟨-84701170,-522615717⟩,⟨45432567,173457263⟩⟩ 684921
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨4,1⟩:G)^5*(⟨10,-7⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨4,1⟩:G)^5*(⟨10,-7⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=17) (n:=7) (j:=1395151488) (m:=(⟨4,1⟩:G)^5) (by decide) (by decide) (by decide) ⟨4,1⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-168,852⟩ (by decide))) (loses (oddOk (p:=149) (n:=7) (j:=48587006549825760) (m:=(⟨10,-7⟩:G)^5) (by decide) (by decide) (by decide) ⟨10,-7⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨150549,138899⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨-72,-895⟩,⟨414,317⟩,⟨-177,-125⟩⟩ ⟨⟨80,-967⟩,⟨-641,-520⟩,⟨472,191⟩⟩ ⟨⟨-168,435⟩,⟨940,267⟩,⟨904,-224⟩⟩ ⟨-364,-399⟩ ⟨-318,-19⟩ ⟨80,-26⟩ (by decide +kernel))
  case hb => exact cpCert ⟨55552701,-846703068⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny0 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨1,0⟩:G) ⟨65,29⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (1 : Cb (⟨1,0⟩:G) ⟨65,29⟩) ⟨65,29⟩ ⟨-919439300,1578416524⟩ := by
  apply noExit φ S _ _ _ vs0 [14, 22] inject0 pre0 loc0
  intro i hi
  simp at hi
  rcases hi with hi|hi
  · obtain rfl : i = ⟨14,by decide⟩ := Fin.ext hi
    exact cut14
  · obtain rfl : i = ⟨22,by decide⟩ := Fin.ext hi
    exact cut22
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny1 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨1,0⟩:G) ⟨65,29⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (obj ⟨1,0⟩ ⟨65,29⟩ ⟨2,1⟩ ⟨-919439300,1578416524⟩) ⟨65,29⟩ ⟨-919439300,1578416524⟩ := by
  apply noExit φ S _ _ _ vs1 [20] inject1 pre1 loc1
  intro i hi
  simp at hi
  · obtain rfl : i = ⟨20,by decide⟩ := Fin.ext hi
    exact cut45
end F128
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma done128 (clh : Squarefree ((⟨1,0⟩:G)*⟨65,29⟩) → Short ⟨1,0⟩ ⟨65,29⟩) : ¬ bad ⟨65,29⟩ := by
  have he : Squarefree (⟨1,0⟩:G) := (by exact IsUnit.squarefree (Zsqrtd.norm_eq_one_iff.mp (by decide)))
  have hf : Squarefree (⟨65,29⟩:G) := (sfTwo ⟨1,-1⟩ ⟨18,47⟩ (by decide) (cp (by decide)) (by decide) (sfTwo ⟨4,1⟩ ⟨7,10⟩ (by decide) (cp (by decide)) (by decide) (sfPrime (by decide))))
  have hp : IsCoprime (⟨1,0⟩:G) ⟨65,29⟩ := (cp (by decide))
  have hh := clh (squarefree_mul_iff.mpr ⟨hp.isRelPrime,he,hf⟩)
  obtain ⟨K,_,_,φ,S⟩ := construct (by decide) he hf hp
    (lower hh (mul_ne_zero he.ne_zero hf.ne_zero))
  apply splitCase (e:=⟨1,0⟩) (f:=⟨65,29⟩) _ ⟨1,0⟩ ⟨2,1⟩ (by decide) (by decide)
    (by unfold multiple;decide)
  · exact F128.deny0 φ S
  · right; right; exact F128.deny1 φ S
namespace F129
def vs0 : List (Rep ⟨1,0⟩ ⟨71,5⟩) := [⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨1194,-943⟩,⟨-66,38⟩,⟨-6,83⟩⟩,⟨23,12⟩,⟨⟨1194,-943⟩,⟨-66,38⟩,⟨-6,83⟩⟩,⟨9,-2⟩⟩,⟨⟨⟨14196,1563⟩,⟨-250,-648⟩,⟨-2530,2646⟩⟩,⟨20,181⟩,⟨⟨14196,1563⟩,⟨-250,-648⟩,⟨-2530,2646⟩⟩,⟨57,-103⟩⟩,⟨⟨⟨3921,6730⟩,⟨137,135⟩,⟨1660,715⟩⟩,⟨34,-15⟩,⟨⟨3921,6730⟩,⟨137,135⟩,⟨1660,715⟩⟩,⟨-9,5⟩⟩,⟨⟨⟨2277,1336⟩,⟨-89,13⟩,⟨-182,-334⟩⟩,⟨-11,64⟩,⟨⟨2277,1336⟩,⟨-89,13⟩,⟨-182,-334⟩⟩,⟨7,-16⟩⟩,⟨⟨⟨-1257,-586⟩,⟨26,55⟩,⟨175,-133⟩⟩,⟨53,-12⟩,⟨⟨-1257,-586⟩,⟨26,55⟩,⟨175,-133⟩⟩,⟨-16,5⟩⟩,⟨⟨⟨-559,-594⟩,⟨-37,41⟩,⟨304,-29⟩⟩,⟨-34,-19⟩,⟨⟨-559,-594⟩,⟨-37,41⟩,⟨304,-29⟩⟩,⟨-1,-7⟩⟩,⟨⟨⟨119,1124⟩,⟨-63,-29⟩,⟨209,-228⟩⟩,⟨-26,-41⟩,⟨⟨119,1124⟩,⟨-63,-29⟩,⟨209,-228⟩⟩,⟨20,9⟩⟩,⟨⟨⟨-1036,7307⟩,⟨-342,-248⟩,⟨1658,-673⟩⟩,⟨15,-44⟩,⟨⟨-1036,7307⟩,⟨-342,-248⟩,⟨1658,-673⟩⟩,⟨-6,-1⟩⟩,⟨⟨⟨-2200,-1339⟩,⟨114,46⟩,⟨72,129⟩⟩,⟨-67,8⟩,⟨⟨-2200,-1339⟩,⟨114,46⟩,⟨72,129⟩⟩,⟨15,29⟩⟩,⟨⟨⟨5508,-7591⟩,⟨267,527⟩,⟨-2355,-28⟩⟩,⟨-49,-6⟩,⟨⟨5508,-7591⟩,⟨267,527⟩,⟨-2355,-28⟩⟩,⟨-3,-21⟩⟩,⟨⟨⟨-32393,-20170⟩,⟨-1938,-1081⟩,⟨-7913,-4679⟩⟩,⟨-33,10⟩,⟨⟨-32393,-20170⟩,⟨-1938,-1081⟩,⟨-7913,-4679⟩⟩,⟨-15,13⟩⟩,⟨⟨⟨-5885,2270⟩,⟨155,-433⟩,⟨52,-529⟩⟩,⟨-58,243⟩,⟨⟨-5885,2270⟩,⟨155,-433⟩,⟨52,-529⟩⟩,⟨14,-50⟩⟩,⟨⟨⟨-799,-1046⟩,⟨-30,73⟩,⟨308,-33⟩⟩,⟨5,-18⟩,⟨⟨-799,-1046⟩,⟨-30,73⟩,⟨308,-33⟩⟩,⟨14,-6⟩⟩,⟨⟨⟨-16144,28395⟩,⟨-1233,-1119⟩,⟨9099,-1911⟩⟩,⟨98,-297⟩,⟨⟨-16144,28395⟩,⟨-1233,-1119⟩,⟨9099,-1911⟩⟩,⟨-1,-68⟩⟩,⟨⟨⟨9560,15545⟩,⟨820,296⟩,⟨778,1647⟩⟩,⟨1,160⟩,⟨⟨9560,15545⟩,⟨820,296⟩,⟨778,1647⟩⟩,⟨-50,-45⟩⟩,⟨⟨⟨-2331,5558⟩,⟨57,309⟩,⟨-101,1977⟩⟩,⟨-1,-96⟩,⟨⟨-2331,5558⟩,⟨57,309⟩,⟨-101,1977⟩⟩,⟨-49,0⟩⟩,⟨⟨⟨-3049,-5204⟩,⟨-157,-251⟩,⟨-530,-1179⟩⟩,⟨12,-97⟩,⟨⟨-3049,-5204⟩,⟨-157,-251⟩,⟨-530,-1179⟩⟩,⟨-23,-24⟩⟩,⟨⟨⟨512,4569⟩,⟨107,270⟩,⟨333,859⟩⟩,⟨38,73⟩,⟨⟨512,4569⟩,⟨107,270⟩,⟨333,859⟩⟩,⟨-17,-13⟩⟩,⟨⟨⟨-17168,-38351⟩,⟨2291,-193⟩,⟨-4047,8234⟩⟩,⟨-171,-304⟩,⟨⟨-17168,-38351⟩,⟨2291,-193⟩,⟨-4047,8234⟩⟩,⟨-120,295⟩⟩,⟨⟨⟨2299,2374⟩,⟨174,-186⟩,⟨-524,-259⟩⟩,⟨28,87⟩,⟨⟨2299,2374⟩,⟨174,-186⟩,⟨-524,-259⟩⟩,⟨-12,65⟩⟩,⟨⟨⟨11261,-9128⟩,⟨607,-569⟩,⟨2646,-2364⟩⟩,⟨29,-4⟩,⟨⟨11261,-9128⟩,⟨607,-569⟩,⟨2646,-2364⟩⟩,⟨7,12⟩⟩,⟨⟨⟨661,-1496⟩,⟨28,-102⟩,⟨143,-305⟩⟩,⟨37,-48⟩,⟨⟨661,-1496⟩,⟨28,-102⟩,⟨143,-305⟩⟩,⟨-35,13⟩⟩,⟨⟨⟨-11060,-3137⟩,⟨-257,354⟩,⟨-68,-989⟩⟩,⟨-116,-55⟩,⟨⟨-11060,-3137⟩,⟨-257,354⟩,⟨-68,-989⟩⟩,⟨35,102⟩⟩,⟨⟨⟨-1662,4555⟩,⟨-76,269⟩,⟨-372,1163⟩⟩,⟨-50,-29⟩,⟨⟨-1662,4555⟩,⟨-76,269⟩,⟨-372,1163⟩⟩,⟨17,19⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre0 : ∀ i, prepared (1 : Cb (⟨1,0⟩:G) ⟨71,5⟩) ⟨71,5⟩ ⟨1714973476,628993900⟩ (picked vs0 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject0 : ∀ i j, Arrives (picked vs0 i).w (picked vs0 j) → i=j := by
  apply injectTags _ (⟨91,97,20⟩ : Place 101) (⟨64,24,187⟩ : Place 241) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc0 : ∀ i : Fin 25, (test left ⟨71,5⟩ ⟨1714973476,628993900⟩ (picked vs0 i).w && test right ⟨71,5⟩ ⟨1714973476,628993900⟩ (picked vs0 i).w) = true → i.val ∈ [10, 14] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut10 : Reject ⟨71,5⟩ ⟨1714973476,628993900⟩ (3*(picked vs0 ⟨10,by decide⟩).t) (picked vs0 ⟨10,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨1714973476,628993900⟩ ⟨1714973476,628993900⟩ ⟨1,0⟩ _ ⟨⟨19397819,-363076184⟩,⟨598347133,622674660⟩,⟨110247605,-628485858⟩⟩ 174545
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨4,1⟩:G)^5*(⟨10,7⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨4,1⟩:G)^5*(⟨10,7⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=17) (n:=7) (j:=1395151488) (m:=(⟨4,1⟩:G)^5) (by decide) (by decide) (by decide) ⟨4,1⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-168,852⟩ (by decide))) (loses (oddOk (p:=149) (n:=7) (j:=48587006549825760) (m:=(⟨10,7⟩:G)^5) (by decide) (by decide) (by decide) ⟨10,7⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨183579,119141⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨629,-600⟩,⟨-257,808⟩,⟨130,-36⟩⟩ ⟨⟨-228,52⟩,⟨385,-249⟩,⟨749,-553⟩⟩ ⟨⟨876,90⟩,⟨1322,629⟩,⟨-168,1⟩⟩ ⟨-448,163⟩ ⟨2,-209⟩ ⟨408,427⟩ (by decide +kernel))
  case hb => exact cpCert ⟨-542640555,403473212⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut14 : Reject ⟨71,5⟩ ⟨1714973476,628993900⟩ (3*(picked vs0 ⟨14,by decide⟩).t) (picked vs0 ⟨14,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨1714973476,628993900⟩ ⟨1714973476,628993900⟩ ⟨1,0⟩ _ ⟨⟨401600604,-536932579⟩,⟨-403548787,-668422895⟩,⟨-344081119,214849007⟩⟩ 367993
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨4,1⟩:G)^5*(⟨10,7⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨4,1⟩:G)^5*(⟨10,7⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=17) (n:=7) (j:=1395151488) (m:=(⟨4,1⟩:G)^5) (by decide) (by decide) (by decide) ⟨4,1⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-168,852⟩ (by decide))) (loses (oddOk (p:=149) (n:=7) (j:=48587006549825760) (m:=(⟨10,7⟩:G)^5) (by decide) (by decide) (by decide) ⟨10,7⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨183579,119141⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨1046,-46⟩,⟨-672,491⟩,⟨-251,208⟩⟩ ⟨⟨311,21⟩,⟨13,-8⟩,⟨-744,936⟩⟩ ⟨⟨583,-105⟩,⟨1262,60⟩,⟨-597,-222⟩⟩ ⟨447,-429⟩ ⟨-29,-366⟩ ⟨-260,-648⟩ (by decide +kernel))
  case hb => exact cpCert ⟨436329333,-550960588⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny0 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨1,0⟩:G) ⟨71,5⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (1 : Cb (⟨1,0⟩:G) ⟨71,5⟩) ⟨71,5⟩ ⟨1714973476,628993900⟩ := by
  apply noExit φ S _ _ _ vs0 [10, 14] inject0 pre0 loc0
  intro i hi
  simp at hi
  rcases hi with hi|hi
  · obtain rfl : i = ⟨10,by decide⟩ := Fin.ext hi
    exact cut10
  · obtain rfl : i = ⟨14,by decide⟩ := Fin.ext hi
    exact cut14
end F129
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma done129 (clh : Squarefree ((⟨1,0⟩:G)*⟨71,5⟩) → Short ⟨1,0⟩ ⟨71,5⟩) : ¬ bad ⟨71,5⟩ := by
  have he : Squarefree (⟨1,0⟩:G) := (by exact IsUnit.squarefree (Zsqrtd.norm_eq_one_iff.mp (by decide)))
  have hf : Squarefree (⟨71,5⟩:G) := (sfTwo ⟨1,-1⟩ ⟨33,38⟩ (by decide) (cp (by decide)) (by decide) (sfTwo ⟨4,1⟩ ⟨10,7⟩ (by decide) (cp (by decide)) (by decide) (sfPrime (by decide))))
  have hp : IsCoprime (⟨1,0⟩:G) ⟨71,5⟩ := (cp (by decide))
  have hh := clh (squarefree_mul_iff.mpr ⟨hp.isRelPrime,he,hf⟩)
  obtain ⟨K,_,_,φ,S⟩ := construct (by decide) he hf hp
    (lower hh (mul_ne_zero he.ne_zero hf.ne_zero))
  apply splitCase (e:=⟨1,0⟩) (f:=⟨71,5⟩) _ ⟨1,0⟩ ⟨2,1⟩ (by decide) (by decide)
    (by unfold multiple;decide)
  · exact F129.deny0 φ S
  · right;left;unfold multiple;decide
namespace F130
def vs0 : List (Rep ⟨1,0⟩ ⟨69,19⟩) := [⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-4450,2237⟩,⟨-28,-289⟩,⟨1072,593⟩⟩,⟨34,-19⟩,⟨⟨-4450,2237⟩,⟨-28,-289⟩,⟨1072,593⟩⟩,⟨1,-12⟩⟩,⟨⟨⟨3718,-5841⟩,⟨188,-355⟩,⟨760,-1312⟩⟩,⟨52,-27⟩,⟨⟨3718,-5841⟩,⟨188,-355⟩,⟨760,-1312⟩⟩,⟨49,6⟩⟩,⟨⟨⟨6105,7450⟩,⟨-553,217⟩,⟨746,-2350⟩⟩,⟨-3,-58⟩,⟨⟨6105,7450⟩,⟨-553,217⟩,⟨746,-2350⟩⟩,⟨29,-44⟩⟩,⟨⟨⟨-988,-3609⟩,⟨231,2⟩,⟨-493,724⟩⟩,⟨-12,13⟩,⟨⟨-988,-3609⟩,⟨231,2⟩,⟨-493,724⟩⟩,⟨17,0⟩⟩,⟨⟨⟨3168,1247⟩,⟨79,-89⟩,⟨80,316⟩⟩,⟨-12,13⟩,⟨⟨3168,1247⟩,⟨79,-89⟩,⟨80,316⟩⟩,⟨-2,0⟩⟩,⟨⟨⟨1326,887⟩,⟨31,-68⟩,⟨-109,29⟩⟩,⟨-40,-61⟩,⟨⟨1326,887⟩,⟨31,-68⟩,⟨-109,29⟩⟩,⟨30,19⟩⟩,⟨⟨⟨-690,-4335⟩,⟨-166,193⟩,⟨1017,288⟩⟩,⟨-4,-1⟩,⟨⟨-690,-4335⟩,⟨-166,193⟩,⟨1017,288⟩⟩,⟨1,1⟩⟩,⟨⟨⟨-3299,-518⟩,⟨92,-170⟩,⟨359,722⟩⟩,⟨-4,-5⟩,⟨⟨-3299,-518⟩,⟨92,-170⟩,⟨359,722⟩⟩,⟨2,1⟩⟩,⟨⟨⟨2670,2947⟩,⟨182,140⟩,⟨705,645⟩⟩,⟨-10,-7⟩,⟨⟨2670,2947⟩,⟨182,140⟩,⟨705,645⟩⟩,⟨-3,1⟩⟩,⟨⟨⟨-5613,-4258⟩,⟨-199,-52⟩,⟨-405,-945⟩⟩,⟨-155,-36⟩,⟨⟨-5613,-4258⟩,⟨-199,-52⟩,⟨-405,-945⟩⟩,⟨-25,-22⟩⟩,⟨⟨⟨-1628,271⟩,⟨187,202⟩,⟨-320,-1000⟩⟩,⟨40,59⟩,⟨⟨-1628,271⟩,⟨187,202⟩,⟨-320,-1000⟩⟩,⟨-28,22⟩⟩,⟨⟨⟨422,1221⟩,⟨-47,30⟩,⟨49,-71⟩⟩,⟨-14,-61⟩,⟨⟨422,1221⟩,⟨-47,30⟩,⟨49,-71⟩⟩,⟨-3,-9⟩⟩,⟨⟨⟨-2675,7646⟩,⟨-342,-576⟩,⟨2758,-964⟩⟩,⟨165,86⟩,⟨⟨-2675,7646⟩,⟨-342,-576⟩,⟨2758,-964⟩⟩,⟨-27,-44⟩⟩,⟨⟨⟨-52669,200216⟩,⟨-10048,-6413⟩,⟨47485,-18911⟩⟩,⟨169,66⟩,⟨⟨-52669,200216⟩,⟨-10048,-6413⟩,⟨47485,-18911⟩⟩,⟨-5,-73⟩⟩,⟨⟨⟨-1364,12003⟩,⟨1140,-387⟩,⟨-1189,-3216⟩⟩,⟨44,-221⟩,⟨⟨-1364,12003⟩,⟨1140,-387⟩,⟨-1189,-3216⟩⟩,⟨-48,56⟩⟩,⟨⟨⟨66824,-1893⟩,⟨-3642,-3451⟩,⟨-10758,16989⟩⟩,⟨-260,-77⟩,⟨⟨66824,-1893⟩,⟨-3642,-3451⟩,⟨-10758,16989⟩⟩,⟨63,-131⟩⟩,⟨⟨⟨-4142,2269⟩,⟨18,-127⟩,⟨745,-143⟩⟩,⟨94,55⟩,⟨⟨-4142,2269⟩,⟨18,-127⟩,⟨745,-143⟩⟩,⟨11,20⟩⟩,⟨⟨⟨-164,-3169⟩,⟨-111,-64⟩,⟨119,-256⟩⟩,⟨-60,-7⟩,⟨⟨-164,-3169⟩,⟨-111,-64⟩,⟨119,-256⟩⟩,⟨14,6⟩⟩,⟨⟨⟨-890,-1289⟩,⟨19,69⟩,⟨408,-255⟩⟩,⟨-15,-34⟩,⟨⟨-890,-1289⟩,⟨19,69⟩,⟨408,-255⟩⟩,⟨-17,6⟩⟩,⟨⟨⟨-13833,-5816⟩,⟨-731,-228⟩,⟨-3153,-696⟩⟩,⟨-77,-110⟩,⟨⟨-13833,-5816⟩,⟨-731,-228⟩,⟨-3153,-696⟩⟩,⟨35,-41⟩⟩,⟨⟨⟨88,1041⟩,⟨-18,6⟩,⟨33,-266⟩⟩,⟨-13,-12⟩,⟨⟨88,1041⟩,⟨-18,6⟩,⟨33,-266⟩⟩,⟨-2,1⟩⟩,⟨⟨⟨-2329,4116⟩,⟨234,25⟩,⟨-494,-625⟩⟩,⟨47,-32⟩,⟨⟨-2329,4116⟩,⟨234,25⟩,⟨-494,-625⟩⟩,⟨-10,19⟩⟩,⟨⟨⟨-795,-1510⟩,⟨-61,-78⟩,⟨-223,-345⟩⟩,⟨1,-6⟩,⟨⟨-795,-1510⟩,⟨-61,-78⟩,⟨-223,-345⟩⟩,⟨2,2⟩⟩,⟨⟨⟨-5622,13595⟩,⟨-197,845⟩,⟨-1060,3459⟩⟩,⟨55,16⟩,⟨⟨-5622,13595⟩,⟨-197,845⟩,⟨-1060,3459⟩⟩,⟨23,0⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre0 : ∀ i, prepared (1 : Cb (⟨1,0⟩:G) ⟨69,19⟩) ⟨69,19⟩ ⟨423074604,1829295604⟩ (picked vs0 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject0 : ∀ i j, Arrives (picked vs0 i).w (picked vs0 j) → i=j := by
  apply injectTags _ (⟨10,14,69⟩ : Place 101) (⟨19,33,24⟩ : Place 181) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc0 : ∀ i : Fin 25, (test left ⟨69,19⟩ ⟨423074604,1829295604⟩ (picked vs0 i).w && test right ⟨69,19⟩ ⟨423074604,1829295604⟩ (picked vs0 i).w) = true → i.val ∈ [0] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut0 : Reject ⟨69,19⟩ ⟨423074604,1829295604⟩ (3*(picked vs0 ⟨0,by decide⟩).t) (picked vs0 ⟨0,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨1829295604,-423074604⟩ ⟨1829295604,-423074604⟩ ⟨1,0⟩ _ ⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩ 5757
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨3,-2⟩:G)^5*(⟨14,1⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨3,-2⟩:G)^5*(⟨14,1⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=13) (n:=7) (j:=163146144) (m:=(⟨3,-2⟩:G)^5) (by decide) (by decide) (by decide) ⟨3,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨239,-29⟩ (by decide))) (loses (oddOk (p:=197) (n:=7) (j:=453690624789797472) (m:=(⟨14,1⟩:G)^5) (by decide) (by decide) (by decide) ⟨14,1⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-147711,-243953⟩ (by decide)))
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
lemma deny0 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨1,0⟩:G) ⟨69,19⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (1 : Cb (⟨1,0⟩:G) ⟨69,19⟩) ⟨69,19⟩ ⟨423074604,1829295604⟩ := by
  apply noExit φ S _ _ _ vs0 [0] inject0 pre0 loc0
  intro i hi
  simp at hi
  · obtain rfl : i = ⟨0,by decide⟩ := Fin.ext hi
    exact cut0
end F130
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma done130 (clh : Squarefree ((⟨1,0⟩:G)*⟨69,19⟩) → Short ⟨1,0⟩ ⟨69,19⟩) : ¬ bad ⟨69,19⟩ := by
  have he : Squarefree (⟨1,0⟩:G) := (by exact IsUnit.squarefree (Zsqrtd.norm_eq_one_iff.mp (by decide)))
  have hf : Squarefree (⟨69,19⟩:G) := (sfTwo ⟨1,-1⟩ ⟨25,44⟩ (by decide) (cp (by decide)) (by decide) (sfTwo ⟨3,-2⟩ ⟨-1,14⟩ (by decide) (cp (by decide)) (by decide) (sfPrime (by decide))))
  have hp : IsCoprime (⟨1,0⟩:G) ⟨69,19⟩ := (cp (by decide))
  have hh := clh (squarefree_mul_iff.mpr ⟨hp.isRelPrime,he,hf⟩)
  obtain ⟨K,_,_,φ,S⟩ := construct (by decide) he hf hp
    (lower hh (mul_ne_zero he.ne_zero hf.ne_zero))
  apply splitCase (e:=⟨1,0⟩) (f:=⟨69,19⟩) _ ⟨1,0⟩ ⟨0,2⟩ (by decide) (by decide)
    (by unfold multiple;decide)
  · exact F130.deny0 φ S
  · right;left;unfold multiple;decide
namespace F131
def vs0 : List (Rep ⟨1,0⟩ ⟨71,9⟩) := [⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨793,744⟩,⟨-39,-23⟩,⟨189,-62⟩⟩,⟨-68,27⟩,⟨⟨793,744⟩,⟨-39,-23⟩,⟨189,-62⟩⟩,⟨-40,20⟩⟩,⟨⟨⟨-1050,3051⟩,⟨-46,181⟩,⟨-224,744⟩⟩,⟨-4,-11⟩,⟨⟨-1050,3051⟩,⟨-46,181⟩,⟨-224,744⟩⟩,⟨3,6⟩⟩,⟨⟨⟨-12890,-1857⟩,⟨343,760⟩,⟨1881,-2852⟩⟩,⟨110,-51⟩,⟨⟨-12890,-1857⟩,⟨343,760⟩,⟨1881,-2852⟩⟩,⟨-19,39⟩⟩,⟨⟨⟨491,724⟩,⟨7,-37⟩,⟨-161,-17⟩⟩,⟨1,-10⟩,⟨⟨491,724⟩,⟨7,-37⟩,⟨-161,-17⟩⟩,⟨-2,0⟩⟩,⟨⟨⟨-4889,3326⟩,⟨192,159⟩,⟨-338,-888⟩⟩,⟨75,-32⟩,⟨⟨-4889,3326⟩,⟨192,159⟩,⟨-338,-888⟩⟩,⟨-6,-22⟩⟩,⟨⟨⟨14412,-20269⟩,⟨826,-1300⟩,⟨3688,-4978⟩⟩,⟨96,145⟩,⟨⟨14412,-20269⟩,⟨826,-1300⟩,⟨3688,-4978⟩⟩,⟨44,20⟩⟩,⟨⟨⟨-1596,79⟩,⟨63,66⟩,⟨151,-330⟩⟩,⟨-32,-23⟩,⟨⟨-1596,79⟩,⟨63,66⟩,⟨151,-330⟩⟩,⟨-1,-21⟩⟩,⟨⟨⟨2372,-2081⟩,⟨-139,64⟩,⟨604,783⟩⟩,⟨24,-95⟩,⟨⟨2372,-2081⟩,⟨-139,64⟩,⟨604,783⟩⟩,⟨-32,15⟩⟩,⟨⟨⟨33087,31540⟩,⟨-1774,821⟩,⟨2880,10399⟩⟩,⟨-377,-688⟩,⟨⟨33087,31540⟩,⟨-1774,821⟩,⟨2880,10399⟩⟩,⟨423,-142⟩⟩,⟨⟨⟨-10731,-14142⟩,⟨-148,-2350⟩,⟨-6817,-8676⟩⟩,⟨-192,-293⟩,⟨⟨-10731,-14142⟩,⟨-148,-2350⟩,⟨-6817,-8676⟩⟩,⟨84,-107⟩⟩,⟨⟨⟨1577,-506⟩,⟨4,-23⟩,⟨188,-527⟩⟩,⟨-37,-80⟩,⟨⟨1577,-506⟩,⟨4,-23⟩,⟨188,-527⟩⟩,⟨31,-41⟩⟩,⟨⟨⟨2484,3051⟩,⟨-158,-1317⟩,⟨-4062,-3026⟩⟩,⟨-346,221⟩,⟨⟨2484,3051⟩,⟨-158,-1317⟩,⟨-4062,-3026⟩⟩,⟨58,-81⟩⟩,⟨⟨⟨-510,2109⟩,⟨112,-43⟩,⟨-369,-339⟩⟩,⟨20,29⟩,⟨⟨-510,2109⟩,⟨112,-43⟩,⟨-369,-339⟩⟩,⟨0,-16⟩⟩,⟨⟨⟨-1583,-1748⟩,⟨24,114⟩,⟨320,-75⟩⟩,⟨40,7⟩,⟨⟨-1583,-1748⟩,⟨24,114⟩,⟨320,-75⟩⟩,⟨-12,-26⟩⟩,⟨⟨⟨17562,16847⟩,⟨1183,366⟩,⟨3592,321⟩⟩,⟨324,-221⟩,⟨⟨17562,16847⟩,⟨1183,366⟩,⟨3592,321⟩⟩,⟨94,-160⟩⟩,⟨⟨⟨2554,-8621⟩,⟨150,393⟩,⟨-1081,444⟩⟩,⟨-14,-29⟩,⟨⟨2554,-8621⟩,⟨150,393⟩,⟨-1081,444⟩⟩,⟨-12,7⟩⟩,⟨⟨⟨-8798,3947⟩,⟨18,-555⟩,⟨1929,1263⟩⟩,⟨-52,-25⟩,⟨⟨-8798,3947⟩,⟨18,-555⟩,⟨1929,1263⟩⟩,⟨9,3⟩⟩,⟨⟨⟨-345,5262⟩,⟨484,-147⟩,⟨-330,-216⟩⟩,⟨-197,-108⟩,⟨⟨-345,5262⟩,⟨484,-147⟩,⟨-330,-216⟩⟩,⟨-13,128⟩⟩,⟨⟨⟨869,-2682⟩,⟨-121,-77⟩,⟨306,995⟩⟩,⟨38,-7⟩,⟨⟨869,-2682⟩,⟨-121,-77⟩,⟨306,995⟩⟩,⟨-3,16⟩⟩,⟨⟨⟨9881,15464⟩,⟨-166,231⟩,⟨3250,196⟩⟩,⟨-3,302⟩,⟨⟨9881,15464⟩,⟨-166,231⟩,⟨3250,196⟩⟩,⟨21,114⟩⟩,⟨⟨⟨19224,-18565⟩,⟨-447,717⟩,⟨-2469,1821⟩⟩,⟨54,199⟩,⟨⟨19224,-18565⟩,⟨-447,717⟩,⟨-2469,1821⟩⟩,⟨28,73⟩⟩,⟨⟨⟨-9965,-15862⟩,⟨-151,705⟩,⟨3346,1210⟩⟩,⟨-65,-242⟩,⟨⟨-9965,-15862⟩,⟨-151,705⟩,⟨3346,1210⟩⟩,⟨-82,61⟩⟩,⟨⟨⟨464,585⟩,⟨31,12⟩,⟨129,-73⟩⟩,⟨54,-31⟩,⟨⟨464,585⟩,⟨31,12⟩,⟨129,-73⟩⟩,⟨36,-16⟩⟩,⟨⟨⟨2684,1229⟩,⟨160,31⟩,⟨570,248⟩⟩,⟨60,-19⟩,⟨⟨2684,1229⟩,⟨160,31⟩,⟨570,248⟩⟩,⟨-3,-20⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre0 : ∀ i, prepared (1 : Cb (⟨1,0⟩:G) ⟨71,9⟩) ⟨71,9⟩ ⟨1516650596,1106835804⟩ (picked vs0 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject0 : ∀ i j, Arrives (picked vs0 i).w (picked vs0 j) → i=j := by
  apply injectTags _ (⟨53,158,224⟩ : Place 281) (⟨20,247,152⟩ : Place 401) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc0 : ∀ i : Fin 25, (test left ⟨71,9⟩ ⟨1516650596,1106835804⟩ (picked vs0 i).w && test right ⟨71,9⟩ ⟨1516650596,1106835804⟩ (picked vs0 i).w) = true → i.val ∈ [2] := by decide +kernel
def vs1 : List (Rep ⟨1,0⟩ ⟨71,9⟩) := [⟨⟨⟨-123302,-7879⟩,⟨-1030,-226⟩,⟨-20433,-31346⟩⟩,⟨-975,636⟩,⟨⟨-1,1⟩,⟨0,-1⟩,⟨0,0⟩⟩,⟨-89,174⟩⟩,⟨⟨⟨9036,-1805⟩,⟨-10,360⟩,⟨-2023,-941⟩⟩,⟨12,117⟩,⟨⟨0,-1⟩,⟨1,-1⟩,⟨0,0⟩⟩,⟨-27,40⟩⟩,⟨⟨⟨-87121,-79058⟩,⟨-6771,-3740⟩,⟨-23347,-12520⟩⟩,⟨177,150⟩,⟨⟨1,-1⟩,⟨1,1⟩,⟨0,0⟩⟩,⟨-110,102⟩⟩,⟨⟨⟨164137,90358⟩,⟨-1003,-10832⟩,⟨-37392,24425⟩⟩,⟨51,186⟩,⟨⟨-1,-1⟩,⟨0,1⟩,⟨0,0⟩⟩,⟨-38,24⟩⟩,⟨⟨⟨-40673,-24264⟩,⟨2495,-748⟩,⟨-2286,13475⟩⟩,⟨-9,330⟩,⟨⟨-1,0⟩,⟨0,1⟩,⟨0,0⟩⟩,⟨-174,206⟩⟩,⟨⟨⟨2768,-563⟩,⟨141,-55⟩,⟨656,-267⟩⟩,⟨-57,0⟩,⟨⟨1,-1⟩,⟨1,0⟩,⟨0,0⟩⟩,⟨-18,-5⟩⟩,⟨⟨⟨8869,-21234⟩,⟨511,-848⟩,⟨3875,-5159⟩⟩,⟨213,210⟩,⟨⟨-1,0⟩,⟨1,-1⟩,⟨0,0⟩⟩,⟨38,135⟩⟩,⟨⟨⟨61609,-21114⟩,⟨3081,-1512⟩,⟨15286,-5883⟩⟩,⟨-357,-222⟩,⟨⟨-1,0⟩,⟨-1,0⟩,⟨0,0⟩⟩,⟨-32,-9⟩⟩,⟨⟨⟨-4156,2263⟩,⟨-245,-152⟩,⟨-2100,-10⟩⟩,⟨102,57⟩,⟨⟨1,-1⟩,⟨0,1⟩,⟨0,0⟩⟩,⟨52,9⟩⟩,⟨⟨⟨3301,24950⟩,⟨-1576,-803⟩,⟨5370,-5487⟩⟩,⟨-153,-228⟩,⟨⟨-1,1⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨45,-97⟩⟩,⟨⟨⟨-586,-5417⟩,⟨331,58⟩,⟨-1221,1061⟩⟩,⟨-96,39⟩,⟨⟨1,-1⟩,⟨0,1⟩,⟨0,0⟩⟩,⟨46,-6⟩⟩,⟨⟨⟨-10922,2419⟩,⟨339,-598⟩,⟨2260,2421⟩⟩,⟨72,-177⟩,⟨⟨-1,-1⟩,⟨-1,0⟩,⟨0,0⟩⟩,⟨75,-31⟩⟩,⟨⟨⟨16399,-7304⟩,⟨10,-546⟩,⟨-3520,4126⟩⟩,⟨-177,240⟩,⟨⟨-1,-1⟩,⟨1,-1⟩,⟨0,0⟩⟩,⟨-277,36⟩⟩,⟨⟨⟨-269060,-389071⟩,⟨-9459,25507⟩,⟨112327,-13266⟩⟩,⟨-195,216⟩,⟨⟨-1,1⟩,⟨-1,0⟩,⟨0,0⟩⟩,⟨-69,25⟩⟩,⟨⟨⟨4897,-530⟩,⟨-667,-61⟩,⟨1095,1965⟩⟩,⟨231,144⟩,⟨⟨-1,-1⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,115⟩⟩,⟨⟨⟨-2315,1350⟩,⟨685,374⟩,⟨-2218,-2005⟩⟩,⟨-15,132⟩,⟨⟨-1,0⟩,⟨1,1⟩,⟨0,0⟩⟩,⟨-22,42⟩⟩,⟨⟨⟨25957,-141298⟩,⟨1635,-7789⟩,⟨4360,-30347⟩⟩,⟨246,309⟩,⟨⟨-1,1⟩,⟨-1,-1⟩,⟨0,0⟩⟩,⟨-182,54⟩⟩,⟨⟨⟨-177845,-208302⟩,⟨-4374,16589⟩,⟨67831,-10822⟩⟩,⟨309,36⟩,⟨⟨-1,0⟩,⟨-1,1⟩,⟨0,0⟩⟩,⟨117,-23⟩⟩,⟨⟨⟨73485,-36854⟩,⟨-2929,-2192⟩,⟨3485,16991⟩⟩,⟨-555,66⟩,⟨⟨0,-1⟩,⟨1,1⟩,⟨0,0⟩⟩,⟨58,171⟩⟩,⟨⟨⟨510,-9829⟩,⟨-31,-638⟩,⟨-247,-2520⟩⟩,⟨30,-99⟩,⟨⟨0,1⟩,⟨1,0⟩,⟨0,0⟩⟩,⟨-54,25⟩⟩,⟨⟨⟨-7113,-58704⟩,⟨-573,-3253⟩,⟨-2442,-13387⟩⟩,⟨138,33⟩,⟨⟨0,0⟩,⟨0,1⟩,⟨0,0⟩⟩,⟨2,-15⟩⟩,⟨⟨⟨26851,50876⟩,⟨1570,-3039⟩,⟨-14038,-238⟩⟩,⟨33,12⟩,⟨⟨-1,1⟩,⟨1,1⟩,⟨0,0⟩⟩,⟨-1,0⟩⟩,⟨⟨⟨-17653,26836⟩,⟨-891,1638⟩,⟨-3982,6661⟩⟩,⟨-45,42⟩,⟨⟨1,-1⟩,⟨1,-1⟩,⟨0,0⟩⟩,⟨-51,-10⟩⟩,⟨⟨⟨-1363,-10950⟩,⟨-836,-1043⟩,⟨-408,-5993⟩⟩,⟨243,12⟩,⟨⟨1,0⟩,⟨0,-1⟩,⟨0,0⟩⟩,⟨33,-88⟩⟩,⟨⟨⟨12426,-4115⟩,⟨-505,-374⟩,⟨-853,2750⟩⟩,⟨66,111⟩,⟨⟨0,-1⟩,⟨1,1⟩,⟨0,0⟩⟩,⟨-5,-57⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre1 : ∀ i, prepared (obj ⟨1,0⟩ ⟨71,9⟩ ⟨2,0⟩ ⟨1516650596,1106835804⟩) ⟨71,9⟩ ⟨1516650596,1106835804⟩ (picked vs1 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject1 : ∀ i j, Arrives (picked vs1 i).w (picked vs1 j) → i=j := by
  apply injectTags _ (⟨53,158,224⟩ : Place 281) (⟨20,247,152⟩ : Place 401) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc1 : ∀ i : Fin 25, (test left ⟨71,9⟩ ⟨1516650596,1106835804⟩ (picked vs1 i).w && test right ⟨71,9⟩ ⟨1516650596,1106835804⟩ (picked vs1 i).w) = true → i.val ∈ [] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut2 : Reject ⟨71,9⟩ ⟨1516650596,1106835804⟩ (3*(picked vs0 ⟨2,by decide⟩).t) (picked vs0 ⟨2,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨1106835804,-1516650596⟩ ⟨1106835804,-1516650596⟩ ⟨1,0⟩ _ ⟨⟨12712572,-890050403⟩,⟨-477842390,-852934487⟩,⟨137634823,621963787⟩⟩ 57421
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨3,-2⟩:G)^5*(⟨14,-1⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨3,-2⟩:G)^5*(⟨14,-1⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=13) (n:=7) (j:=163146144) (m:=(⟨3,-2⟩:G)^5) (by decide) (by decide) (by decide) ⟨3,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨239,-29⟩ (by decide))) (loses (oddOk (p:=197) (n:=7) (j:=453690624789797472) (m:=(⟨14,-1⟩:G)^5) (by decide) (by decide) (by decide) ⟨14,-1⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨294956,72596⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨-685,606⟩,⟨-440,-679⟩,⟨-303,-196⟩⟩ ⟨⟨244,82⟩,⟨-32,-248⟩,⟨-1047,155⟩⟩ ⟨⟨-96,-1438⟩,⟨-683,41⟩,⟨-323,22⟩⟩ ⟨-398,450⟩ ⟨188,-375⟩ ⟨-493,-285⟩ (by decide +kernel))
  case hb => exact cpCert ⟨480816877,-481417436⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny0 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨1,0⟩:G) ⟨71,9⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (1 : Cb (⟨1,0⟩:G) ⟨71,9⟩) ⟨71,9⟩ ⟨1516650596,1106835804⟩ := by
  apply noExit φ S _ _ _ vs0 [2] inject0 pre0 loc0
  intro i hi
  simp at hi
  · obtain rfl : i = ⟨2,by decide⟩ := Fin.ext hi
    exact cut2
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny1 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨1,0⟩:G) ⟨71,9⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (obj ⟨1,0⟩ ⟨71,9⟩ ⟨2,0⟩ ⟨1516650596,1106835804⟩) ⟨71,9⟩ ⟨1516650596,1106835804⟩ := by
  apply noExit φ S _ _ _ vs1 [] inject1 pre1 loc1
  intro i hi
  simp at hi
end F131
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma done131 (clh : Squarefree ((⟨1,0⟩:G)*⟨71,9⟩) → Short ⟨1,0⟩ ⟨71,9⟩) : ¬ bad ⟨71,9⟩ := by
  have he : Squarefree (⟨1,0⟩:G) := (by exact IsUnit.squarefree (Zsqrtd.norm_eq_one_iff.mp (by decide)))
  have hf : Squarefree (⟨71,9⟩:G) := (sfTwo ⟨1,-1⟩ ⟨31,40⟩ (by decide) (cp (by decide)) (by decide) (sfTwo ⟨3,-2⟩ ⟨1,14⟩ (by decide) (cp (by decide)) (by decide) (sfPrime (by decide))))
  have hp : IsCoprime (⟨1,0⟩:G) ⟨71,9⟩ := (cp (by decide))
  have hh := clh (squarefree_mul_iff.mpr ⟨hp.isRelPrime,he,hf⟩)
  obtain ⟨K,_,_,φ,S⟩ := construct (by decide) he hf hp
    (lower hh (mul_ne_zero he.ne_zero hf.ne_zero))
  apply splitCase (e:=⟨1,0⟩) (f:=⟨71,9⟩) _ ⟨1,0⟩ ⟨2,0⟩ (by decide) (by decide)
    (by unfold multiple;decide)
  · exact F131.deny0 φ S
  · right; right; exact F131.deny1 φ S
namespace F132
def vs0 : List (Rep ⟨1,0⟩ ⟨63,35⟩) := [⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-2320,3239⟩,⟨-58,227⟩,⟨-431,896⟩⟩,⟨32,-5⟩,⟨⟨-2320,3239⟩,⟨-58,227⟩,⟨-431,896⟩⟩,⟨1,20⟩⟩,⟨⟨⟨-372,749⟩,⟨-45,-77⟩,⟨246,35⟩⟩,⟨-1,70⟩,⟨⟨-372,749⟩,⟨-45,-77⟩,⟨246,35⟩⟩,⟨-17,19⟩⟩,⟨⟨⟨-715,-804⟩,⟨-57,-34⟩,⟨-188,-157⟩⟩,⟨33,-2⟩,⟨⟨-715,-804⟩,⟨-57,-34⟩,⟨-188,-157⟩⟩,⟨-22,-17⟩⟩,⟨⟨⟨-3334,2799⟩,⟨252,-1⟩,⟨-357,-993⟩⟩,⟨-32,-5⟩,⟨⟨-3334,2799⟩,⟨252,-1⟩,⟨-357,-993⟩⟩,⟨10,15⟩⟩,⟨⟨⟨-2334,-8043⟩,⟨1305,-130⟩,⟨402,4780⟩⟩,⟨148,-77⟩,⟨⟨-2334,-8043⟩,⟨1305,-130⟩,⟨402,4780⟩⟩,⟨126,30⟩⟩,⟨⟨⟨-73,-2860⟩,⟨-57,-148⟩,⟨-107,-662⟩⟩,⟨-19,16⟩,⟨⟨-73,-2860⟩,⟨-57,-148⟩,⟨-107,-662⟩⟩,⟨4,-3⟩⟩,⟨⟨⟨-221,-94⟩,⟨-17,-2⟩,⟨-72,-3⟩⟩,⟨-9,-16⟩,⟨⟨-221,-94⟩,⟨-17,-2⟩,⟨-72,-3⟩⟩,⟨-8,-5⟩⟩,⟨⟨⟨-1259,268⟩,⟨1,-56⟩,⟨194,122⟩⟩,⟨-19,-46⟩,⟨⟨-1259,268⟩,⟨1,-56⟩,⟨194,122⟩⟩,⟨7,-20⟩⟩,⟨⟨⟨5774,-97⟩,⟨516,-361⟩,⟨1119,-1559⟩⟩,⟨-2,33⟩,⟨⟨5774,-97⟩,⟨516,-361⟩,⟨1119,-1559⟩⟩,⟨11,-8⟩⟩,⟨⟨⟨-418,751⟩,⟨-78,-94⟩,⟨241,-219⟩⟩,⟨-82,33⟩,⟨⟨-418,751⟩,⟨-78,-94⟩,⟨241,-219⟩⟩,⟨8,23⟩⟩,⟨⟨⟨368,2165⟩,⟨-67,14⟩,⟨111,-509⟩⟩,⟨-10,33⟩,⟨⟨368,2165⟩,⟨-67,14⟩,⟨111,-509⟩⟩,⟨-2,-15⟩⟩,⟨⟨⟨159,-4632⟩,⟨-84,-329⟩,⟨-319,-1349⟩⟩,⟨61,-86⟩,⟨⟨159,-4632⟩,⟨-84,-329⟩,⟨-319,-1349⟩⟩,⟨23,-11⟩⟩,⟨⟨⟨-5590,-2083⟩,⟨215,-303⟩,⟨329,1386⟩⟩,⟨75,2⟩,⟨⟨-5590,-2083⟩,⟨215,-303⟩,⟨329,1386⟩⟩,⟨-22,28⟩⟩,⟨⟨⟨-11192,-2685⟩,⟨-811,-214⟩,⟨-3938,-623⟩⟩,⟨200,-19⟩,⟨⟨-11192,-2685⟩,⟨-811,-214⟩,⟨-3938,-623⟩⟩,⟨85,18⟩⟩,⟨⟨⟨1564,637⟩,⟨-60,-58⟩,⟨-223,425⟩⟩,⟨-8,7⟩,⟨⟨1564,637⟩,⟨-60,-58⟩,⟨-223,425⟩⟩,⟨5,2⟩⟩,⟨⟨⟨-1050,-7337⟩,⟨150,249⟩,⟨106,572⟩⟩,⟨-70,-13⟩,⟨⟨-1050,-7337⟩,⟨150,249⟩,⟨106,572⟩⟩,⟨18,5⟩⟩,⟨⟨⟨2449,2264⟩,⟨181,82⟩,⟨657,460⟩⟩,⟨-11,-26⟩,⟨⟨2449,2264⟩,⟨181,82⟩,⟨657,460⟩⟩,⟨3,4⟩⟩,⟨⟨⟨-3161,-1644⟩,⟨-348,580⟩,⟨-3393,64⟩⟩,⟨-72,-95⟩,⟨⟨-3161,-1644⟩,⟨-348,580⟩,⟨-3393,64⟩⟩,⟨33,-6⟩⟩,⟨⟨⟨-732,-5309⟩,⟨-265,251⟩,⟨1651,384⟩⟩,⟨19,-30⟩,⟨⟨-732,-5309⟩,⟨-265,251⟩,⟨1651,384⟩⟩,⟨-28,11⟩⟩,⟨⟨⟨-4622,673⟩,⟨-249,2⟩,⟨-1255,122⟩⟩,⟨-116,61⟩,⟨⟨-4622,673⟩,⟨-249,2⟩,⟨-1255,122⟩⟩,⟨10,43⟩⟩,⟨⟨⟨-690,-983⟩,⟨1,67⟩,⟨292,-105⟩⟩,⟨-23,-2⟩,⟨⟨-690,-983⟩,⟨1,67⟩,⟨292,-105⟩⟩,⟨2,-5⟩⟩,⟨⟨⟨-867,-330⟩,⟨67,46⟩,⟨256,-306⟩⟩,⟨23,30⟩,⟨⟨-867,-330⟩,⟨67,46⟩,⟨256,-306⟩⟩,⟨1,26⟩⟩,⟨⟨⟨-4132,8925⟩,⟨-451,-334⟩,⟨2270,-574⟩⟩,⟨-8,-63⟩,⟨⟨-4132,8925⟩,⟨-451,-334⟩,⟨2270,-574⟩⟩,⟨3,15⟩⟩,⟨⟨⟨1563,2572⟩,⟨-154,95⟩,⟨224,-828⟩⟩,⟨-19,4⟩,⟨⟨1563,2572⟩,⟨-154,95⟩,⟨224,-828⟩⟩,⟨-2,8⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre0 : ∀ i, prepared (1 : Cb (⟨1,0⟩:G) ⟨63,35⟩) ⟨63,35⟩ ⟨-1597942332,1107581300⟩ (picked vs0 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject0 : ∀ i j, Arrives (picked vs0 i).w (picked vs0 j) → i=j := by
  apply injectTags _ (⟨32,21,29⟩ : Place 41) (⟨162,82,156⟩ : Place 181) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc0 : ∀ i : Fin 25, (test left ⟨63,35⟩ ⟨-1597942332,1107581300⟩ (picked vs0 i).w && test right ⟨63,35⟩ ⟨-1597942332,1107581300⟩ (picked vs0 i).w) = true → i.val ∈ [12] := by decide +kernel
def vs1 : List (Rep ⟨1,0⟩ ⟨63,35⟩) := [⟨⟨⟨-25768,15023⟩,⟨-886,1142⟩,⟨-5205,3267⟩⟩,⟨96,-219⟩,⟨⟨-1,1⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨-87,-83⟩⟩,⟨⟨⟨10363,-3052⟩,⟨-255,628⟩,⟨-2914,-2366⟩⟩,⟨-225,-42⟩,⟨⟨-1,-1⟩,⟨-1,1⟩,⟨0,0⟩⟩,⟨25,39⟩⟩,⟨⟨⟨-1133,1466⟩,⟨-72,-147⟩,⟨679,-188⟩⟩,⟨-87,-12⟩,⟨⟨-1,-1⟩,⟨1,1⟩,⟨0,0⟩⟩,⟨-9,-10⟩⟩,⟨⟨⟨-799,-3900⟩,⟨-287,71⟩,⟨1112,709⟩⟩,⟨96,135⟩,⟨⟨0,1⟩,⟨-1,1⟩,⟨0,0⟩⟩,⟨-37,105⟩⟩,⟨⟨⟨-73894,32183⟩,⟨172,-3678⟩,⟨12922,4357⟩⟩,⟨33,-18⟩,⟨⟨-1,1⟩,⟨1,1⟩,⟨0,0⟩⟩,⟨2,3⟩⟩,⟨⟨⟨-24993,704⟩,⟨523,2193⟩,⟨5293,-10540⟩⟩,⟨-96,159⟩,⟨⟨-1,0⟩,⟨1,-1⟩,⟨0,0⟩⟩,⟨18,-25⟩⟩,⟨⟨⟨-15602,4841⟩,⟨84,-918⟩,⟨3049,1873⟩⟩,⟨-150,159⟩,⟨⟨-1,-1⟩,⟨1,1⟩,⟨0,0⟩⟩,⟨63,56⟩⟩,⟨⟨⟨-160361,-176200⟩,⟨11693,-7120⟩,⟨-8205,56702⟩⟩,⟨-33,-270⟩,⟨⟨-1,-1⟩,⟨0,-1⟩,⟨0,0⟩⟩,⟨71,-27⟩⟩,⟨⟨⟨-30605,-1690⟩,⟨-615,14⟩,⟨-5973,-3911⟩⟩,⟨-39,96⟩,⟨⟨-1,-1⟩,⟨0,1⟩,⟨0,0⟩⟩,⟨-78,43⟩⟩,⟨⟨⟨-29642,268295⟩,⟨4594,17526⟩,⟨-7310,73236⟩⟩,⟨-618,-843⟩,⟨⟨-1,-1⟩,⟨1,0⟩,⟨0,0⟩⟩,⟨243,-359⟩⟩,⟨⟨⟨-42270,32177⟩,⟨1699,765⟩,⟨787,19940⟩⟩,⟨255,-642⟩,⟨⟨-1,0⟩,⟨1,-1⟩,⟨0,0⟩⟩,⟨-9,-187⟩⟩,⟨⟨⟨1003,-53040⟩,⟨189,2759⟩,⟨2138,1651⟩⟩,⟨-402,303⟩,⟨⟨0,-1⟩,⟨-1,1⟩,⟨0,0⟩⟩,⟨222,-76⟩⟩,⟨⟨⟨-59439,60716⟩,⟨4729,-369⟩,⟨-8960,-17809⟩⟩,⟨-114,-75⟩,⟨⟨-1,0⟩,⟨1,-1⟩,⟨0,0⟩⟩,⟨48,14⟩⟩,⟨⟨⟨-1328,1769⟩,⟨53,-10⟩,⟨18,-469⟩⟩,⟨30,9⟩,⟨⟨-1,-1⟩,⟨0,-1⟩,⟨0,0⟩⟩,⟨-4,-15⟩⟩,⟨⟨⟨804,-1419⟩,⟨49,-110⟩,⟨157,-526⟩⟩,⟨-30,-39⟩,⟨⟨0,0⟩,⟨1,-1⟩,⟨0,0⟩⟩,⟨-6,-2⟩⟩,⟨⟨⟨50880,-23865⟩,⟨-4092,349⟩,⟨2170,20478⟩⟩,⟨102,-495⟩,⟨⟨0,0⟩,⟨1,0⟩,⟨0,0⟩⟩,⟨230,-237⟩⟩,⟨⟨⟨22003,82⟩,⟨301,647⟩,⟨-266,-2898⟩⟩,⟨135,-138⟩,⟨⟨1,-1⟩,⟨1,0⟩,⟨0,0⟩⟩,⟨37,-75⟩⟩,⟨⟨⟨64703,59328⟩,⟨5655,3199⟩,⟨19222,12302⟩⟩,⟨-705,-24⟩,⟨⟨0,1⟩,⟨1,-1⟩,⟨0,0⟩⟩,⟨-81,440⟩⟩,⟨⟨⟨19255,79232⟩,⟨-4370,-3393⟩,⟨7834,-996⟩⟩,⟨255,-222⟩,⟨⟨-1,-1⟩,⟨1,0⟩,⟨0,0⟩⟩,⟨15,25⟩⟩,⟨⟨⟨5120,-4125⟩,⟨-223,92⟩,⟨-70,951⟩⟩,⟨66,51⟩,⟨⟨0,1⟩,⟨-1,0⟩,⟨0,0⟩⟩,⟨12,-13⟩⟩,⟨⟨⟨47291,16186⟩,⟨-682,518⟩,⟨-6062,-6636⟩⟩,⟨-513,318⟩,⟨⟨1,1⟩,⟨1,0⟩,⟨0,0⟩⟩,⟨433,-30⟩⟩,⟨⟨⟨-20359,12288⟩,⟨-472,684⟩,⟨-2610,-831⟩⟩,⟨-306,-285⟩,⟨⟨0,1⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨-5,-150⟩⟩,⟨⟨⟨-1594,-9837⟩,⟨177,-266⟩,⟨-614,2000⟩⟩,⟨240,93⟩,⟨⟨0,1⟩,⟨1,-1⟩,⟨0,0⟩⟩,⟨-30,95⟩⟩,⟨⟨⟨-31762,5227⟩,⟨1582,940⟩,⟨1377,-7643⟩⟩,⟨-66,9⟩,⟨⟨1,1⟩,⟨0,1⟩,⟨0,0⟩⟩,⟨-25,-39⟩⟩,⟨⟨⟨7443,14408⟩,⟨101,-518⟩,⟨-1393,724⟩⟩,⟨261,-156⟩,⟨⟨-1,0⟩,⟨-1,1⟩,⟨0,0⟩⟩,⟨214,3⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre1 : ∀ i, prepared (obj ⟨1,0⟩ ⟨63,35⟩ ⟨0,1⟩ ⟨-1597942332,1107581300⟩) ⟨63,35⟩ ⟨-1597942332,1107581300⟩ (picked vs1 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject1 : ∀ i j, Arrives (picked vs1 i).w (picked vs1 j) → i=j := by
  apply injectTags _ (⟨32,21,29⟩ : Place 41) (⟨162,82,156⟩ : Place 181) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc1 : ∀ i : Fin 25, (test left ⟨63,35⟩ ⟨-1597942332,1107581300⟩ (picked vs1 i).w && test right ⟨63,35⟩ ⟨-1597942332,1107581300⟩ (picked vs1 i).w) = true → i.val ∈ [1, 6] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut12 : Reject ⟨63,35⟩ ⟨-1597942332,1107581300⟩ (3*(picked vs0 ⟨12,by decide⟩).t) (picked vs0 ⟨12,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨1107581300,1597942332⟩ ⟨1107581300,1597942332⟩ ⟨1,0⟩ _ ⟨⟨285144021,831753608⟩,⟨-412640118,710457827⟩,⟨999373850,172026220⟩⟩ 167509
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨7,0⟩:G)^5*(⟨7,-2⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨7,0⟩:G)^5*(⟨7,-2⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=7) (n:=7) (j:=1152960) (m:=(⟨7,0⟩:G)^5) (by decide) (by decide) (by decide) ⟨7,0⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-2101,-2101⟩ (by decide))) (loses (oddOk (p:=53) (n:=7) (j:=12451938082272) (m:=(⟨7,-2⟩:G)^5) (by decide) (by decide) (by decide) ⟨7,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨5734,1969⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨23,376⟩,⟨-720,777⟩,⟨-686,-133⟩⟩ ⟨⟨-371,477⟩,⟨-127,633⟩,⟨674,-479⟩⟩ ⟨⟨-1013,783⟩,⟨151,-29⟩,⟨158,619⟩⟩ ⟨-763,237⟩ ⟨-417,-199⟩ ⟨-211,436⟩ (by decide +kernel))
  case hb => exact cpCert ⟨-290918483,604440828⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut26 : Reject ⟨63,35⟩ ⟨-1597942332,1107581300⟩ (3*(picked vs1 ⟨1,by decide⟩).t) (picked vs1 ⟨1,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨1107581300,1597942332⟩ ⟨1107581300,1597942332⟩ ⟨1,0⟩ _ ⟨⟨346763939,-738882522⟩,⟨-486113701,961047536⟩,⟨697770305,311676673⟩⟩ 274836
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨7,0⟩:G)^5*(⟨7,-2⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨7,0⟩:G)^5*(⟨7,-2⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=7) (n:=7) (j:=1152960) (m:=(⟨7,0⟩:G)^5) (by decide) (by decide) (by decide) ⟨7,0⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-2101,-2101⟩ (by decide))) (loses (oddOk (p:=53) (n:=7) (j:=12451938082272) (m:=(⟨7,-2⟩:G)^5) (by decide) (by decide) (by decide) ⟨7,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨5734,1969⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨-236,281⟩,⟨273,-920⟩,⟨178,183⟩⟩ ⟨⟨120,364⟩,⟨-161,291⟩,⟨-861,-492⟩⟩ ⟨⟨1429,118⟩,⟨1100,-107⟩,⟨585,-136⟩⟩ ⟨769,-58⟩ ⟨-467,-112⟩ ⟨253,-201⟩ (by decide +kernel))
  case hb => exact cpCert ⟨-122590259,676380908⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut31 : Reject ⟨63,35⟩ ⟨-1597942332,1107581300⟩ (3*(picked vs1 ⟨6,by decide⟩).t) (picked vs1 ⟨6,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨1107581300,1597942332⟩ ⟨1107581300,1597942332⟩ ⟨1,0⟩ _ ⟨⟨36502450,671483771⟩,⟨-563102726,-148885918⟩,⟨-142205695,898594393⟩⟩ 254005
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨7,0⟩:G)^5*(⟨7,-2⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨7,0⟩:G)^5*(⟨7,-2⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=7) (n:=7) (j:=1152960) (m:=(⟨7,0⟩:G)^5) (by decide) (by decide) (by decide) ⟨7,0⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-2101,-2101⟩ (by decide))) (loses (oddOk (p:=53) (n:=7) (j:=12451938082272) (m:=(⟨7,-2⟩:G)^5) (by decide) (by decide) (by decide) ⟨7,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨5734,1969⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨-205,-107⟩,⟨-684,96⟩,⟨795,22⟩⟩ ⟨⟨-912,444⟩,⟨-206,38⟩,⟨366,-290⟩⟩ ⟨⟨114,562⟩,⟨1602,-333⟩,⟨1044,32⟩⟩ ⟨358,41⟩ ⟨-92,-63⟩ ⟨-26,922⟩ (by decide +kernel))
  case hb => exact cpCert ⟨-524750467,-386146644⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny0 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨1,0⟩:G) ⟨63,35⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (1 : Cb (⟨1,0⟩:G) ⟨63,35⟩) ⟨63,35⟩ ⟨-1597942332,1107581300⟩ := by
  apply noExit φ S _ _ _ vs0 [12] inject0 pre0 loc0
  intro i hi
  simp at hi
  · obtain rfl : i = ⟨12,by decide⟩ := Fin.ext hi
    exact cut12
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny1 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨1,0⟩:G) ⟨63,35⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (obj ⟨1,0⟩ ⟨63,35⟩ ⟨0,1⟩ ⟨-1597942332,1107581300⟩) ⟨63,35⟩ ⟨-1597942332,1107581300⟩ := by
  apply noExit φ S _ _ _ vs1 [1, 6] inject1 pre1 loc1
  intro i hi
  simp at hi
  rcases hi with hi|hi
  · obtain rfl : i = ⟨1,by decide⟩ := Fin.ext hi
    exact cut26
  · obtain rfl : i = ⟨6,by decide⟩ := Fin.ext hi
    exact cut31
end F132
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma done132 (clh : Squarefree ((⟨1,0⟩:G)*⟨63,35⟩) → Short ⟨1,0⟩ ⟨63,35⟩) : ¬ bad ⟨63,35⟩ := by
  have he : Squarefree (⟨1,0⟩:G) := (by exact IsUnit.squarefree (Zsqrtd.norm_eq_one_iff.mp (by decide)))
  have hf : Squarefree (⟨63,35⟩:G) := (sfTwo ⟨1,-1⟩ ⟨14,49⟩ (by decide) (cp (by decide)) (by decide) (sfTwo ⟨7,-2⟩ ⟨0,7⟩ (by decide) (cp (by decide)) (by decide) (inertSF 7 ⟨0,1⟩ (by decide) (by decide) (by decide) (by decide))))
  have hp : IsCoprime (⟨1,0⟩:G) ⟨63,35⟩ := (cp (by decide))
  have hh := clh (squarefree_mul_iff.mpr ⟨hp.isRelPrime,he,hf⟩)
  obtain ⟨K,_,_,φ,S⟩ := construct (by decide) he hf hp
    (lower hh (mul_ne_zero he.ne_zero hf.ne_zero))
  apply splitCase (e:=⟨1,0⟩) (f:=⟨63,35⟩) _ ⟨1,0⟩ ⟨0,1⟩ (by decide) (by decide)
    (by unfold multiple;decide)
  · exact F132.deny0 φ S
  · right; right; exact F132.deny1 φ S
namespace F133
def vs0 : List (Rep ⟨1,0⟩ ⟨53,49⟩) := [⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨762,-691⟩,⟨32,-52⟩,⟨194,-233⟩⟩,⟨19,30⟩,⟨⟨762,-691⟩,⟨32,-52⟩,⟨194,-233⟩⟩,⟨11,7⟩⟩,⟨⟨⟨-7227,-4312⟩,⟨261,-410⟩,⟨461,1963⟩⟩,⟨-9,-26⟩,⟨⟨-7227,-4312⟩,⟨261,-410⟩,⟨461,1963⟩⟩,⟨-1,-2⟩⟩,⟨⟨⟨-10975,176⟩,⟨-549,310⟩,⟨-2540,680⟩⟩,⟨-7,-22⟩,⟨⟨-10975,176⟩,⟨-549,310⟩,⟨-2540,680⟩⟩,⟨3,-5⟩⟩,⟨⟨⟨-5341,-2014⟩,⟨118,-307⟩,⟨522,1201⟩⟩,⟨47,42⟩,⟨⟨-5341,-2014⟩,⟨118,-307⟩,⟨522,1201⟩⟩,⟨-2,40⟩⟩,⟨⟨⟨-8784,5995⟩,⟨-275,565⟩,⟨-1729,1938⟩⟩,⟨-65,-38⟩,⟨⟨-8784,5995⟩,⟨-275,565⟩,⟨-1729,1938⟩⟩,⟨4,-32⟩⟩,⟨⟨⟨10,579⟩,⟨5,-9⟩,⟨-66,-103⟩⟩,⟨3,10⟩,⟨⟨10,579⟩,⟨5,-9⟩,⟨-66,-103⟩⟩,⟨4,3⟩⟩,⟨⟨⟨1925,-4068⟩,⟨-172,10⟩,⟨550,185⟩⟩,⟨-34,55⟩,⟨⟨1925,-4068⟩,⟨-172,10⟩,⟨550,185⟩⟩,⟨-39,7⟩⟩,⟨⟨⟨121,2510⟩,⟨72,125⟩,⟨160,590⟩⟩,⟨5,32⟩,⟨⟨121,2510⟩,⟨72,125⟩,⟨160,590⟩⟩,⟨16,1⟩⟩,⟨⟨⟨-30758,2705⟩,⟨1624,591⟩,⟨1177,-7684⟩⟩,⟨136,199⟩,⟨⟨-30758,2705⟩,⟨1624,591⟩,⟨1177,-7684⟩⟩,⟨38,-97⟩⟩,⟨⟨⟨-9370,14591⟩,⟨854,-418⟩,⟨-2846,-2928⟩⟩,⟨30,-11⟩,⟨⟨-9370,14591⟩,⟨854,-418⟩,⟨-2846,-2928⟩⟩,⟨-4,11⟩⟩,⟨⟨⟨-1249,-3250⟩,⟨-48,199⟩,⟨840,-40⟩⟩,⟨41,-30⟩,⟨⟨-1249,-3250⟩,⟨-48,199⟩,⟨840,-40⟩⟩,⟨27,0⟩⟩,⟨⟨⟨-3297,2878⟩,⟨-89,230⟩,⟨-612,849⟩⟩,⟨11,-36⟩,⟨⟨-3297,2878⟩,⟨-89,230⟩,⟨-612,849⟩⟩,⟨-11,15⟩⟩,⟨⟨⟨500,749⟩,⟨-12,-43⟩,⟨-192,139⟩⟩,⟨-32,25⟩,⟨⟨500,749⟩,⟨-12,-43⟩,⟨-192,139⟩⟩,⟨0,-8⟩⟩,⟨⟨⟨4102,-13913⟩,⟨775,51⟩,⟨-1167,2389⟩⟩,⟨208,203⟩,⟨⟨4102,-13913⟩,⟨775,51⟩,⟨-1167,2389⟩⟩,⟨-97,-77⟩⟩,⟨⟨⟨9245,-9458⟩,⟨-794,313⟩,⟨1801,3278⟩⟩,⟨79,24⟩,⟨⟨9245,-9458⟩,⟨-794,313⟩,⟨1801,3278⟩⟩,⟨-3,-40⟩⟩,⟨⟨⟨-714,-7495⟩,⟨-170,-537⟩,⟨47,-1554⟩⟩,⟨110,-103⟩,⟨⟨-714,-7495⟩,⟨-170,-537⟩,⟨47,-1554⟩⟩,⟨-15,64⟩⟩,⟨⟨⟨517,982⟩,⟨62,39⟩,⟨214,182⟩⟩,⟨-5,14⟩,⟨⟨517,982⟩,⟨62,39⟩,⟨214,182⟩⟩,⟨2,-4⟩⟩,⟨⟨⟨-1312,1183⟩,⟨104,-20⟩,⟨-181,-398⟩⟩,⟨-23,2⟩,⟨⟨-1312,1183⟩,⟨104,-20⟩,⟨-181,-398⟩⟩,⟨0,8⟩⟩,⟨⟨⟨30106,2009⟩,⟨-198,1482⟩,⟨-3214,-5217⟩⟩,⟨143,258⟩,⟨⟨30106,2009⟩,⟨-198,1482⟩,⟨-3214,-5217⟩⟩,⟨39,-13⟩⟩,⟨⟨⟨16099,-9794⟩,⟨727,1516⟩,⟨-6193,61⟩⟩,⟨277,-48⟩,⟨⟨16099,-9794⟩,⟨727,1516⟩,⟨-6193,61⟩⟩,⟨-4,-132⟩⟩,⟨⟨⟨-11424,-7081⟩,⟨-968,-175⟩,⟨-2774,-1647⟩⟩,⟨22,-195⟩,⟨⟨-11424,-7081⟩,⟨-968,-175⟩,⟨-2774,-1647⟩⟩,⟨-59,70⟩⟩,⟨⟨⟨-136,-99⟩,⟨4,9⟩,⟨33,-26⟩⟩,⟨6,-1⟩,⟨⟨-136,-99⟩,⟨4,9⟩,⟨33,-26⟩⟩,⟨0,-3⟩⟩,⟨⟨⟨376,-731⟩,⟨-16,-91⟩,⟨-220,-410⟩⟩,⟨-68,-55⟩,⟨⟨376,-731⟩,⟨-16,-91⟩,⟨-220,-410⟩⟩,⟨36,5⟩⟩,⟨⟨⟨1991,-788⟩,⟨74,-94⟩,⟨428,-336⟩⟩,⟨-25,36⟩,⟨⟨1991,-788⟩,⟨74,-94⟩,⟨428,-336⟩⟩,⟨2,-3⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre0 : ∀ i, prepared (1 : Cb (⟨1,0⟩:G) ⟨53,49⟩) ⟨53,49⟩ ⟨-1628669012,-1089117316⟩ (picked vs0 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject0 : ∀ i j, Arrives (picked vs0 i).w (picked vs0 j) → i=j := by
  apply injectTags _ (⟨10,76,51⟩ : Place 101) (⟨91,92,71⟩ : Place 101) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc0 : ∀ i : Fin 25, (test left ⟨53,49⟩ ⟨-1628669012,-1089117316⟩ (picked vs0 i).w && test right ⟨53,49⟩ ⟨-1628669012,-1089117316⟩ (picked vs0 i).w) = true → i.val ∈ [20] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut20 : Reject ⟨53,49⟩ ⟨-1628669012,-1089117316⟩ (3*(picked vs0 ⟨20,by decide⟩).t) (picked vs0 ⟨20,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨-1089117316,1628669012⟩ ⟨-109913124,869291068⟩ ⟨1,0⟩ _ ⟨⟨-420843109,-591978980⟩,⟨13723767,819409934⟩,⟨-699717878,365709000⟩⟩ 348350
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨2,1⟩:G)^5*(⟨20,-11⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨2,1⟩:G)^4*(⟨20,-11⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (lost5 (p:=⟨2,1⟩) (q:=⟨2,-1⟩) (fromPrime (by decide)) (by decide) (cpCert ⟨-1,0⟩ (by decide)) (special5 _ _) 4) (cpCert ⟨-4,2⟩ (by decide))) (loses (oddOk (p:=521) (n:=7) (j:=1085754860137404804672) (m:=(⟨20,-11⟩:G)^5) (by decide) (by decide) (by decide) ⟨20,-11⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨1735636,390651⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨200,-584⟩,⟨-444,-340⟩,⟨-348,-156⟩⟩ ⟨⟨-289,405⟩,⟨-171,-287⟩,⟨459,-306⟩⟩ ⟨⟨-827,60⟩,⟨229,-488⟩,⟨-803,-377⟩⟩ ⟨-314,-125⟩ ⟨215,-470⟩ ⟨484,-1771⟩ (by decide +kernel))
  case hb => exact cpCert ⟨569126133,-256350380⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny0 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨1,0⟩:G) ⟨53,49⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (1 : Cb (⟨1,0⟩:G) ⟨53,49⟩) ⟨53,49⟩ ⟨-1628669012,-1089117316⟩ := by
  apply noExit φ S _ _ _ vs0 [20] inject0 pre0 loc0
  intro i hi
  simp at hi
  · obtain rfl : i = ⟨20,by decide⟩ := Fin.ext hi
    exact cut20
end F133
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma done133 (clh : Squarefree ((⟨1,0⟩:G)*⟨53,49⟩) → Short ⟨1,0⟩ ⟨53,49⟩) : ¬ bad ⟨53,49⟩ := by
  have he : Squarefree (⟨1,0⟩:G) := (by exact IsUnit.squarefree (Zsqrtd.norm_eq_one_iff.mp (by decide)))
  have hf : Squarefree (⟨53,49⟩:G) := (sfTwo ⟨1,-1⟩ ⟨2,51⟩ (by decide) (cp (by decide)) (by decide) (sfTwo ⟨2,1⟩ ⟨11,20⟩ (by decide) (cp (by decide)) (by decide) (sfPrime (by decide))))
  have hp : IsCoprime (⟨1,0⟩:G) ⟨53,49⟩ := (cp (by decide))
  have hh := clh (squarefree_mul_iff.mpr ⟨hp.isRelPrime,he,hf⟩)
  obtain ⟨K,_,_,φ,S⟩ := construct (by decide) he hf hp
    (lower hh (mul_ne_zero he.ne_zero hf.ne_zero))
  apply splitCase (e:=⟨1,0⟩) (f:=⟨53,49⟩) _ ⟨1,0⟩ ⟨2,2⟩ (by decide) (by decide)
    (by unfold multiple;decide)
  · exact F133.deny0 φ S
  · right;left;unfold multiple;decide
namespace F134
def vs0 : List (Rep ⟨1,0⟩ ⟨71,13⟩) := [⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨278,1195⟩,⟨-72,36⟩,⟨-44,-280⟩⟩,⟨78,-7⟩,⟨⟨278,1195⟩,⟨-72,36⟩,⟨-44,-280⟩⟩,⟨-40,-46⟩⟩,⟨⟨⟨13633,3772⟩,⟨-639,607⟩,⟨-540,-3028⟩⟩,⟨5,128⟩,⟨⟨13633,3772⟩,⟨-639,607⟩,⟨-540,-3028⟩⟩,⟨-8,44⟩⟩,⟨⟨⟨-1745,-468⟩,⟨-112,50⟩,⟨-316,-41⟩⟩,⟨-80,37⟩,⟨⟨-1745,-468⟩,⟨-112,50⟩,⟨-316,-41⟩⟩,⟨11,11⟩⟩,⟨⟨⟨4743,3322⟩,⟨278,185⟩,⟨1051,717⟩⟩,⟨-25,-2⟩,⟨⟨4743,3322⟩,⟨278,185⟩,⟨1051,717⟩⟩,⟨0,-7⟩⟩,⟨⟨⟨-5046,11729⟩,⟨-199,722⟩,⟨-1081,2945⟩⟩,⟨16,5⟩,⟨⟨-5046,11729⟩,⟨-199,722⟩,⟨-1081,2945⟩⟩,⟨5,7⟩⟩,⟨⟨⟨4068,-577⟩,⟨336,-39⟩,⟨1083,243⟩⟩,⟨0,1⟩,⟨⟨4068,-577⟩,⟨336,-39⟩,⟨1083,243⟩⟩,⟨0,0⟩⟩,⟨⟨⟨10473,292⟩,⟨557,-486⟩,⟨922,-915⟩⟩,⟨79,40⟩,⟨⟨10473,292⟩,⟨557,-486⟩,⟨922,-915⟩⟩,⟨17,-16⟩⟩,⟨⟨⟨-2863,84⟩,⟨-186,29⟩,⟨-747,-16⟩⟩,⟨39,-10⟩,⟨⟨-2863,84⟩,⟨-186,29⟩,⟨-747,-16⟩⟩,⟨10,-4⟩⟩,⟨⟨⟨2303,-1440⟩,⟨-15,-109⟩,⟨399,-221⟩⟩,⟨-95,74⟩,⟨⟨2303,-1440⟩,⟨-15,-109⟩,⟨399,-221⟩⟩,⟨62,-9⟩⟩,⟨⟨⟨-485,-486⟩,⟨-25,35⟩,⟨236,-30⟩⟩,⟨11,14⟩,⟨⟨-485,-486⟩,⟨-25,35⟩,⟨236,-30⟩⟩,⟨-1,-10⟩⟩,⟨⟨⟨2092,1649⟩,⟨-134,72⟩,⟨53,-601⟩⟩,⟨28,-33⟩,⟨⟨2092,1649⟩,⟨-134,72⟩,⟨53,-601⟩⟩,⟨11,-7⟩⟩,⟨⟨⟨24394,-14237⟩,⟨-1503,-624⟩,⟨430,6757⟩⟩,⟨68,23⟩,⟨⟨24394,-14237⟩,⟨-1503,-624⟩,⟨430,6757⟩⟩,⟨17,-16⟩⟩,⟨⟨⟨410,3513⟩,⟨-3,154⟩,⟨-122,911⟩⟩,⟨-20,-27⟩,⟨⟨410,3513⟩,⟨-3,154⟩,⟨-122,911⟩⟩,⟨-1,18⟩⟩,⟨⟨⟨-2101,6660⟩,⟨-74,396⟩,⟨-407,1627⟩⟩,⟨-1,0⟩,⟨⟨-2101,6660⟩,⟨-74,396⟩,⟨-407,1627⟩⟩,⟨0,0⟩⟩,⟨⟨⟨736,-2941⟩,⟨390,334⟩,⟨-1956,-631⟩⟩,⟨133,138⟩,⟨⟨736,-2941⟩,⟨390,334⟩,⟨-1956,-631⟩⟩,⟨23,89⟩⟩,⟨⟨⟨9588,4545⟩,⟨-458,406⟩,⟨-359,-2523⟩⟩,⟨0,-1⟩,⟨⟨9588,4545⟩,⟨-458,406⟩,⟨-359,-2523⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-11291,-2772⟩,⟨256,933⟩,⟨2889,-1377⟩⟩,⟨17,-40⟩,⟨⟨-11291,-2772⟩,⟨256,933⟩,⟨2889,-1377⟩⟩,⟨3,-6⟩⟩,⟨⟨⟨7153,-23962⟩,⟨208,-1470⟩,⟨1616,-6065⟩⟩,⟨-150,-49⟩,⟨⟨7153,-23962⟩,⟨208,-1470⟩,⟨1616,-6065⟩⟩,⟨-57,39⟩⟩,⟨⟨⟨-669,982⟩,⟨64,10⟩,⟨-129,-242⟩⟩,⟨40,-19⟩,⟨⟨-669,982⟩,⟨64,10⟩,⟨-129,-242⟩⟩,⟨-4,17⟩⟩,⟨⟨⟨-4912,11⟩,⟨-128,-326⟩,⟨1492,1423⟩⟩,⟨-15,-158⟩,⟨⟨-4912,11⟩,⟨-128,-326⟩,⟨1492,1423⟩⟩,⟨-91,81⟩⟩,⟨⟨⟨4036,-3⟩,⟨80,77⟩,⟨39,-496⟩⟩,⟨10,131⟩,⟨⟨4036,-3⟩,⟨80,77⟩,⟨39,-496⟩⟩,⟨59,21⟩⟩,⟨⟨⟨-2533,1324⟩,⟨-258,-21⟩,⟨1429,57⟩⟩,⟨-71,-150⟩,⟨⟨-2533,1324⟩,⟨-258,-21⟩,⟨1429,57⟩⟩,⟨-49,-54⟩⟩,⟨⟨⟨102108,-20607⟩,⟨-1016,6054⟩,⟨-18299,-17949⟩⟩,⟨-128,307⟩,⟨⟨102108,-20607⟩,⟨-1016,6054⟩,⟨-18299,-17949⟩⟩,⟨8,-125⟩⟩,⟨⟨⟨-2433,-260⟩,⟨-21,68⟩,⟨788,-75⟩⟩,⟨-105,46⟩,⟨⟨-2433,-260⟩,⟨-21,68⟩,⟨788,-75⟩⟩,⟨-19,-5⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre0 : ∀ i, prepared (1 : Cb (⟨1,0⟩:G) ⟨71,13⟩) ⟨71,13⟩ ⟨1209498916,1541379788⟩ (picked vs0 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject0 : ∀ i j, Arrives (picked vs0 i).w (picked vs0 j) → i=j := by
  apply injectTags _ (⟨32,31,21⟩ : Place 41) (⟨10,1,100⟩ : Place 101) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc0 : ∀ i : Fin 25, (test left ⟨71,13⟩ ⟨1209498916,1541379788⟩ (picked vs0 i).w && test right ⟨71,13⟩ ⟨1209498916,1541379788⟩ (picked vs0 i).w) = true → i.val ∈ [] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny0 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨1,0⟩:G) ⟨71,13⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (1 : Cb (⟨1,0⟩:G) ⟨71,13⟩) ⟨71,13⟩ ⟨1209498916,1541379788⟩ := by
  apply noExit φ S _ _ _ vs0 [] inject0 pre0 loc0
  intro i hi
  simp at hi
end F134
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma done134 (clh : Squarefree ((⟨1,0⟩:G)*⟨71,13⟩) → Short ⟨1,0⟩ ⟨71,13⟩) : ¬ bad ⟨71,13⟩ := by
  have he : Squarefree (⟨1,0⟩:G) := (by exact IsUnit.squarefree (Zsqrtd.norm_eq_one_iff.mp (by decide)))
  have hf : Squarefree (⟨71,13⟩:G) := (sfTwo ⟨1,-1⟩ ⟨29,42⟩ (by decide) (cp (by decide)) (by decide) (sfTwo ⟨2,1⟩ ⟨20,11⟩ (by decide) (cp (by decide)) (by decide) (sfPrime (by decide))))
  have hp : IsCoprime (⟨1,0⟩:G) ⟨71,13⟩ := (cp (by decide))
  have hh := clh (squarefree_mul_iff.mpr ⟨hp.isRelPrime,he,hf⟩)
  obtain ⟨K,_,_,φ,S⟩ := construct (by decide) he hf hp
    (lower hh (mul_ne_zero he.ne_zero hf.ne_zero))
  apply splitCase (e:=⟨1,0⟩) (f:=⟨71,13⟩) _ ⟨1,0⟩ ⟨2,2⟩ (by decide) (by decide)
    (by unfold multiple;decide)
  · exact F134.deny0 φ S
  · right;left;unfold multiple;decide
namespace F135
def vs0 : List (Rep ⟨1,0⟩ ⟨57,45⟩) := [⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-166,-97⟩,⟨-1,8⟩,⟨66,-15⟩⟩,⟨-20,11⟩,⟨⟨-166,-97⟩,⟨-1,8⟩,⟨66,-15⟩⟩,⟨6,-7⟩⟩,⟨⟨⟨2257,-1354⟩,⟨69,-139⟩,⟨486,-517⟩⟩,⟨-16,41⟩,⟨⟨2257,-1354⟩,⟨69,-139⟩,⟨486,-517⟩⟩,⟨15,2⟩⟩,⟨⟨⟨-6065,18326⟩,⟨419,-903⟩,⟨-2239,-1303⟩⟩,⟨17,212⟩,⟨⟨-6065,18326⟩,⟨419,-903⟩,⟨-2239,-1303⟩⟩,⟨-26,-19⟩⟩,⟨⟨⟨-212,1721⟩,⟨36,57⟩,⟨196,386⟩⟩,⟨-4,-31⟩,⟨⟨-212,1721⟩,⟨36,57⟩,⟨196,386⟩⟩,⟨-15,21⟩⟩,⟨⟨⟨4740,3203⟩,⟨-227,240⟩,⟨-172,-1453⟩⟩,⟨-42,43⟩,⟨⟨4740,3203⟩,⟨-227,240⟩,⟨-172,-1453⟩⟩,⟨10,32⟩⟩,⟨⟨⟨-27205,38198⟩,⟨-1593,-1860⟩,⟨11440,130⟩⟩,⟨217,278⟩,⟨⟨-27205,38198⟩,⟨-1593,-1860⟩,⟨11440,130⟩⟩,⟨-11,32⟩⟩,⟨⟨⟨-569,-1372⟩,⟨-25,45⟩,⟨232,310⟩⟩,⟨-85,-28⟩,⟨⟨-569,-1372⟩,⟨-25,45⟩,⟨232,310⟩⟩,⟨-4,-9⟩⟩,⟨⟨⟨404,1121⟩,⟨18,24⟩,⟨153,279⟩⟩,⟨52,47⟩,⟨⟨404,1121⟩,⟨18,24⟩,⟨153,279⟩⟩,⟨-19,-11⟩⟩,⟨⟨⟨3022,1395⟩,⟨-121,185⟩,⟨-105,-790⟩⟩,⟨19,60⟩,⟨⟨3022,1395⟩,⟨-121,185⟩,⟨-105,-790⟩⟩,⟨19,15⟩⟩,⟨⟨⟨6697,1484⟩,⟨39,458⟩,⟨-1222,-881⟩⟩,⟨-163,-10⟩,⟨⟨6697,1484⟩,⟨39,458⟩,⟨-1222,-881⟩⟩,⟨32,-78⟩⟩,⟨⟨⟨7029,-1220⟩,⟨-394,-169⟩,⟨-215,1818⟩⟩,⟨-57,62⟩,⟨⟨7029,-1220⟩,⟨-394,-169⟩,⟨-215,1818⟩⟩,⟨29,-13⟩⟩,⟨⟨⟨10889,-12628⟩,⟨270,-895⟩,⟨1787,-3418⟩⟩,⟨49,-40⟩,⟨⟨10889,-12628⟩,⟨270,-895⟩,⟨1787,-3418⟩⟩,⟨-10,2⟩⟩,⟨⟨⟨-4123,-4648⟩,⟨69,140⟩,⟨1326,-319⟩⟩,⟨61,-166⟩,⟨⟨-4123,-4648⟩,⟨69,140⟩,⟨1326,-319⟩⟩,⟨-41,-19⟩⟩,⟨⟨⟨-2129,814⟩,⟨-102,-85⟩,⟨204,-67⟩⟩,⟨-43,-80⟩,⟨⟨-2129,814⟩,⟨-102,-85⟩,⟨204,-67⟩⟩,⟨44,2⟩⟩,⟨⟨⟨100,-265⟩,⟨-17,2⟩,⟨62,74⟩⟩,⟨8,-13⟩,⟨⟨100,-265⟩,⟨-17,2⟩,⟨62,74⟩⟩,⟨8,2⟩⟩,⟨⟨⟨-694,-6137⟩,⟨340,-24⟩,⟨-883,1221⟩⟩,⟨-50,61⟩,⟨⟨-694,-6137⟩,⟨340,-24⟩,⟨-883,1221⟩⟩,⟨60,5⟩⟩,⟨⟨⟨487,18⟩,⟨-34,-5⟩,⟨12,68⟩⟩,⟨1,-30⟩,⟨⟨487,18⟩,⟨-34,-5⟩,⟨12,68⟩⟩,⟨11,8⟩⟩,⟨⟨⟨-7254,-5477⟩,⟨326,-412⟩,⟨279,2006⟩⟩,⟨-63,68⟩,⟨⟨-7254,-5477⟩,⟨326,-412⟩,⟨279,2006⟩⟩,⟨66,-20⟩⟩,⟨⟨⟨3671,2474⟩,⟨92,383⟩,⟨-669,223⟩⟩,⟨-65,-118⟩,⟨⟨3671,2474⟩,⟨92,383⟩,⟨-669,223⟩⟩,⟨61,10⟩⟩,⟨⟨⟨-10847,15014⟩,⟨1066,-327⟩,⟨-2872,-3605⟩⟩,⟨-145,8⟩,⟨⟨-10847,15014⟩,⟨1066,-327⟩,⟨-2872,-3605⟩⟩,⟨84,41⟩⟩,⟨⟨⟨-1972,-3147⟩,⟨2,122⟩,⟨762,112⟩⟩,⟨44,-69⟩,⟨⟨-1972,-3147⟩,⟨2,122⟩,⟨762,112⟩⟩,⟨-4,-27⟩⟩,⟨⟨⟨7522,-1647⟩,⟨46,439⟩,⟨-1554,-1100⟩⟩,⟨-62,-15⟩,⟨⟨7522,-1647⟩,⟨46,439⟩,⟨-1554,-1100⟩⟩,⟨-8,-32⟩⟩,⟨⟨⟨2687,4806⟩,⟨255,205⟩,⟨946,1040⟩⟩,⟨59,6⟩,⟨⟨2687,4806⟩,⟨255,205⟩,⟨946,1040⟩⟩,⟨-8,11⟩⟩,⟨⟨⟨3119,-440⟩,⟨-49,-272⟩,⟨1221,-777⟩⟩,⟨25,178⟩,⟨⟨3119,-440⟩,⟨-49,-272⟩,⟨1221,-777⟩⟩,⟨-6,-45⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre0 : ∀ i, prepared (1 : Cb (⟨1,0⟩:G) ⟨57,45⟩) ⟨57,45⟩ ⟨-1979788068,-401022900⟩ (picked vs0 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject0 : ∀ i j, Arrives (picked vs0 i).w (picked vs0 j) → i=j := by
  apply injectTags _ (⟨9,36,6⟩ : Place 41) (⟨11,16,4⟩ : Place 61) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc0 : ∀ i : Fin 25, (test left ⟨57,45⟩ ⟨-1979788068,-401022900⟩ (picked vs0 i).w && test right ⟨57,45⟩ ⟨-1979788068,-401022900⟩ (picked vs0 i).w) = true → i.val ∈ [] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny0 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨1,0⟩:G) ⟨57,45⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (1 : Cb (⟨1,0⟩:G) ⟨57,45⟩) ⟨57,45⟩ ⟨-1979788068,-401022900⟩ := by
  apply noExit φ S _ _ _ vs0 [] inject0 pre0 loc0
  intro i hi
  simp at hi
end F135
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma done135 (clh : Squarefree ((⟨1,0⟩:G)*⟨57,45⟩) → Short ⟨1,0⟩ ⟨57,45⟩) : ¬ bad ⟨57,45⟩ := by
  have he : Squarefree (⟨1,0⟩:G) := (by exact IsUnit.squarefree (Zsqrtd.norm_eq_one_iff.mp (by decide)))
  have hf : Squarefree (⟨57,45⟩:G) := (sfTwo ⟨1,-1⟩ ⟨6,51⟩ (by decide) (cp (by decide)) (by decide) (sfTwo ⟨17,-2⟩ ⟨0,3⟩ (by decide) (cp (by decide)) (by decide) (inertSF 3 ⟨0,1⟩ (by decide) (by decide) (by decide) (by decide))))
  have hp : IsCoprime (⟨1,0⟩:G) ⟨57,45⟩ := (cp (by decide))
  have hh := clh (squarefree_mul_iff.mpr ⟨hp.isRelPrime,he,hf⟩)
  obtain ⟨K,_,_,φ,S⟩ := construct (by decide) he hf hp
    (lower hh (mul_ne_zero he.ne_zero hf.ne_zero))
  apply splitCase (e:=⟨1,0⟩) (f:=⟨57,45⟩) _ ⟨1,0⟩ ⟨0,0⟩ (by decide) (by decide)
    (by unfold multiple;decide)
  · exact F135.deny0 φ S
  · left;exact divCert (by decide)
namespace F136
def vs0 : List (Rep ⟨1,0⟩ ⟨63,37⟩) := [⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨1089,170⟩,⟨-7,-2⟩,⟨-157,83⟩⟩,⟨-57,28⟩,⟨⟨1089,170⟩,⟨-7,-2⟩,⟨-157,83⟩⟩,⟨-42,-8⟩⟩,⟨⟨⟨-1549,208⟩,⟨-34,-43⟩,⟨420,106⟩⟩,⟨-25,62⟩,⟨⟨-1549,208⟩,⟨-34,-43⟩,⟨420,106⟩⟩,⟨1,-20⟩⟩,⟨⟨⟨-12807,-14026⟩,⟨-737,613⟩,⟨1325,-1175⟩⟩,⟨-105,316⟩,⟨⟨-12807,-14026⟩,⟨-737,613⟩,⟨1325,-1175⟩⟩,⟨4,-76⟩⟩,⟨⟨⟨100,-169⟩,⟨-12,-13⟩,⟨31,99⟩⟩,⟨-28,5⟩,⟨⟨100,-169⟩,⟨-12,-13⟩,⟨31,99⟩⟩,⟨2,-5⟩⟩,⟨⟨⟨-23186,37807⟩,⟨2393,-697⟩,⟨-6701,-7953⟩⟩,⟨-68,-233⟩,⟨⟨-23186,37807⟩,⟨2393,-697⟩,⟨-6701,-7953⟩⟩,⟨39,77⟩⟩,⟨⟨⟨-2498,-3649⟩,⟨-204,-156⟩,⟨-767,-788⟩⟩,⟨1,-26⟩,⟨⟨-2498,-3649⟩,⟨-204,-156⟩,⟨-767,-788⟩⟩,⟨-10,2⟩⟩,⟨⟨⟨-2758,-1377⟩,⟨-382,-243⟩,⟨-103,-1286⟩⟩,⟨14,-125⟩,⟨⟨-2758,-1377⟩,⟨-382,-243⟩,⟨-103,-1286⟩⟩,⟨-21,44⟩⟩,⟨⟨⟨28731,-13198⟩,⟨-1675,-471⟩,⟨1290,7515⟩⟩,⟨212,113⟩,⟨⟨28731,-13198⟩,⟨-1675,-471⟩,⟨1290,7515⟩⟩,⟨-44,-109⟩⟩,⟨⟨⟨666,3655⟩,⟨172,202⟩,⟨538,689⟩⟩,⟨-13,62⟩,⟨⟨666,3655⟩,⟨172,202⟩,⟨538,689⟩⟩,⟨-9,31⟩⟩,⟨⟨⟨12585,-878⟩,⟨-69,726⟩,⟨-2108,-2200⟩⟩,⟨5,12⟩,⟨⟨12585,-878⟩,⟨-69,726⟩,⟨-2108,-2200⟩⟩,⟨0,1⟩⟩,⟨⟨⟨-2740,527⟩,⟨-139,97⟩,⟨-586,286⟩⟩,⟨-28,17⟩,⟨⟨-2740,527⟩,⟨-139,97⟩,⟨-586,286⟩⟩,⟨-8,10⟩⟩,⟨⟨⟨-2019,-966⟩,⟨60,-36⟩,⟨-386,313⟩⟩,⟨92,65⟩,⟨⟨-2019,-966⟩,⟨60,-36⟩,⟨-386,313⟩⟩,⟨5,-32⟩⟩,⟨⟨⟨-1364,-23667⟩,⟨-888,1246⟩,⟨6282,2024⟩⟩,⟨0,247⟩,⟨⟨-1364,-23667⟩,⟨-888,1246⟩,⟨6282,2024⟩⟩,⟨154,-126⟩⟩,⟨⟨⟨1762,227⟩,⟨-147,-154⟩,⟨-115,265⟩⟩,⟨-98,-83⟩,⟨⟨1762,227⟩,⟨-147,-154⟩,⟨-115,265⟩⟩,⟨-32,14⟩⟩,⟨⟨⟨-70266,-28673⟩,⟨1655,3919⟩,⟨11409,-12018⟩⟩,⟨-185,66⟩,⟨⟨-70266,-28673⟩,⟨1655,3919⟩,⟨11409,-12018⟩⟩,⟨-12,-53⟩⟩,⟨⟨⟨1157,946⟩,⟨-36,62⟩,⟨-123,-400⟩⟩,⟨38,-7⟩,⟨⟨1157,946⟩,⟨-36,62⟩,⟨-123,-400⟩⟩,⟨-12,-5⟩⟩,⟨⟨⟨-180,-1275⟩,⟨82,-28⟩,⟨-35,233⟩⟩,⟨52,27⟩,⟨⟨-180,-1275⟩,⟨82,-28⟩,⟨-35,233⟩⟩,⟨-20,4⟩⟩,⟨⟨⟨-9090,18339⟩,⟨-1260,-393⟩,⟨3353,-2192⟩⟩,⟨218,115⟩,⟨⟨-9090,18339⟩,⟨-1260,-393⟩,⟨3353,-2192⟩⟩,⟨-17,-160⟩⟩,⟨⟨⟨-6268,-4601⟩,⟨-414,-125⟩,⟨-1641,-769⟩⟩,⟨16,-15⟩,⟨⟨-6268,-4601⟩,⟨-414,-125⟩,⟨-1641,-769⟩⟩,⟨-8,5⟩⟩,⟨⟨⟨7233,732⟩,⟨850,208⟩,⟨4104,-589⟩⟩,⟨-166,-151⟩,⟨⟨7233,732⟩,⟨850,208⟩,⟨4104,-589⟩⟩,⟨45,30⟩⟩,⟨⟨⟨-56,-8953⟩,⟨-183,458⟩,⟨2697,532⟩⟩,⟨146,51⟩,⟨⟨-56,-8953⟩,⟨-183,458⟩,⟨2697,532⟩⟩,⟨13,9⟩⟩,⟨⟨⟨7210,31737⟩,⟨1015,1490⟩,⟨2959,6952⟩⟩,⟨-98,123⟩,⟨⟨7210,31737⟩,⟨1015,1490⟩,⟨2959,6952⟩⟩,⟨0,-59⟩⟩,⟨⟨⟨1970,-1677⟩,⟨-184,101⟩,⟨423,239⟩⟩,⟨-2,85⟩,⟨⟨1970,-1677⟩,⟨-184,101⟩,⟨423,239⟩⟩,⟨-11,32⟩⟩,⟨⟨⟨-16199,-2946⟩,⟨1301,-119⟩,⟨-1572,-468⟩⟩,⟨-95,182⟩,⟨⟨-16199,-2946⟩,⟨1301,-119⟩,⟨-1572,-468⟩⟩,⟨55,15⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre0 : ∀ i, prepared (1 : Cb (⟨1,0⟩:G) ⟨63,37⟩) ⟨63,37⟩ ⟨-1840346172,973224172⟩ (picked vs0 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject0 : ∀ i j, Arrives (picked vs0 i).w (picked vs0 j) → i=j := by
  apply injectTags _ (⟨10,30,38⟩ : Place 101) (⟨91,52,31⟩ : Place 101) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc0 : ∀ i : Fin 25, (test left ⟨63,37⟩ ⟨-1840346172,973224172⟩ (picked vs0 i).w && test right ⟨63,37⟩ ⟨-1840346172,973224172⟩ (picked vs0 i).w) = true → i.val ∈ [] := by decide +kernel
def vs1 : List (Rep ⟨1,0⟩ ⟨63,37⟩) := [⟨⟨⟨-3869,39136⟩,⟨695,2677⟩,⟨2676,10321⟩⟩,⟨-90,33⟩,⟨⟨-1,1⟩,⟨0,1⟩,⟨0,0⟩⟩,⟨-22,-3⟩⟩,⟨⟨⟨2512,22085⟩,⟨589,1130⟩,⟨1869,5151⟩⟩,⟨150,69⟩,⟨⟨1,1⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨-81,17⟩⟩,⟨⟨⟨96020,-61401⟩,⟨-6434,-946⟩,⟨5671,26099⟩⟩,⟨0,-111⟩,⟨⟨0,-1⟩,⟨1,-1⟩,⟨0,0⟩⟩,⟨-43,-18⟩⟩,⟨⟨⟨-668,-10527⟩,⟨-1987,2374⟩,⟨3872,11005⟩⟩,⟨-288,-213⟩,⟨⟨0,1⟩,⟨-1,1⟩,⟨0,0⟩⟩,⟨110,-51⟩⟩,⟨⟨⟨64164,1893⟩,⟨3245,-1129⟩,⟨11491,-4774⟩⟩,⟨-3,552⟩,⟨⟨0,0⟩,⟨1,-1⟩,⟨0,0⟩⟩,⟨-126,-254⟩⟩,⟨⟨⟨-5803,-9706⟩,⟨1119,552⟩,⟨-3805,544⟩⟩,⟨339,-186⟩,⟨⟨1,-1⟩,⟨-1,1⟩,⟨0,0⟩⟩,⟨48,58⟩⟩,⟨⟨⟨29225,-2192⟩,⟨-253,1828⟩,⟨-4410,-5484⟩⟩,⟨-141,120⟩,⟨⟨-1,-1⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨-57,-16⟩⟩,⟨⟨⟨57350,815⟩,⟨4480,-1236⟩,⟨16157,-6496⟩⟩,⟨-459,186⟩,⟨⟨1,-1⟩,⟨-1,-1⟩,⟨0,0⟩⟩,⟨365,156⟩⟩,⟨⟨⟨-25460,29181⟩,⟨2818,-594⟩,⟨-4437,-3729⟩⟩,⟨-528,243⟩,⟨⟨0,1⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨-188,234⟩⟩,⟨⟨⟨545,1162⟩,⟨46,193⟩,⟨-387,425⟩⟩,⟨-45,-12⟩,⟨⟨-1,-1⟩,⟨0,-1⟩,⟨0,0⟩⟩,⟨2,12⟩⟩,⟨⟨⟨-15455,27034⟩,⟨-535,1486⟩,⟨5967,-14855⟩⟩,⟨-207,-570⟩,⟨⟨-1,1⟩,⟨0,1⟩,⟨0,0⟩⟩,⟨179,327⟩⟩,⟨⟨⟨-44562,-13523⟩,⟨-2911,-237⟩,⟨-10835,1502⟩⟩,⟨141,510⟩,⟨⟨-1,0⟩,⟨1,-1⟩,⟨0,0⟩⟩,⟨150,29⟩⟩,⟨⟨⟨-74257,56048⟩,⟨5470,-844⟩,⟨-9747,-24715⟩⟩,⟨-261,-204⟩,⟨⟨1,-1⟩,⟨0,-1⟩,⟨0,0⟩⟩,⟨83,-108⟩⟩,⟨⟨⟨-25791,-13258⟩,⟨409,-1342⟩,⟨864,4426⟩⟩,⟨39,-210⟩,⟨⟨1,0⟩,⟨0,1⟩,⟨0,0⟩⟩,⟨-48,-74⟩⟩,⟨⟨⟨-127212,-20109⟩,⟨6497,1560⟩,⟨5355,-12517⟩⟩,⟨264,585⟩,⟨⟨0,0⟩,⟨0,-1⟩,⟨0,0⟩⟩,⟨85,-180⟩⟩,⟨⟨⟨108850,234549⟩,⟨10518,10454⟩,⟨35452,50771⟩⟩,⟨-15,-114⟩,⟨⟨0,1⟩,⟨1,-1⟩,⟨0,0⟩⟩,⟨-27,-34⟩⟩,⟨⟨⟨-13844,-31763⟩,⟨1923,-469⟩,⟨-3661,7409⟩⟩,⟨-30,-27⟩,⟨⟨-1,1⟩,⟨-1,-1⟩,⟨0,0⟩⟩,⟨-8,0⟩⟩,⟨⟨⟨2825,1258⟩,⟨9,-247⟩,⟨-469,115⟩⟩,⟨-33,108⟩,⟨⟨-1,-1⟩,⟨-1,1⟩,⟨0,0⟩⟩,⟨34,6⟩⟩,⟨⟨⟨-1279,-4478⟩,⟨-48,204⟩,⟨1063,-407⟩⟩,⟨105,-66⟩,⟨⟨-1,-1⟩,⟨1,1⟩,⟨0,0⟩⟩,⟨-3,-1⟩⟩,⟨⟨⟨-69976,-30859⟩,⟨-3676,-722⟩,⟨-13736,-4329⟩⟩,⟨393,360⟩,⟨⟨1,-1⟩,⟨1,0⟩,⟨0,0⟩⟩,⟨55,-57⟩⟩,⟨⟨⟨7338,3285⟩,⟨-903,-1319⟩,⟨-6100,1203⟩⟩,⟨-117,-150⟩,⟨⟨0,0⟩,⟨-1,0⟩,⟨0,0⟩⟩,⟨-7,-39⟩⟩,⟨⟨⟨49248,-2783⟩,⟨792,-1394⟩,⟨9549,-9336⟩⟩,⟨81,474⟩,⟨⟨-1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨-196,390⟩⟩,⟨⟨⟨-8663,33226⟩,⟨-543,1656⟩,⟨-641,4976⟩⟩,⟨-51,-264⟩,⟨⟨-1,1⟩,⟨1,-1⟩,⟨0,0⟩⟩,⟨-129,-35⟩⟩,⟨⟨⟨-14113,-1610⟩,⟨357,878⟩,⟨2567,-4091⟩⟩,⟨75,18⟩,⟨⟨-1,-1⟩,⟨-1,1⟩,⟨0,0⟩⟩,⟨-8,-6⟩⟩,⟨⟨⟨8521,17198⟩,⟨826,762⟩,⟨2747,3819⟩⟩,⟨-39,66⟩,⟨⟨1,1⟩,⟨-1,0⟩,⟨0,0⟩⟩,⟨-9,-23⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre1 : ∀ i, prepared (obj ⟨1,0⟩ ⟨63,37⟩ ⟨0,2⟩ ⟨-1840346172,973224172⟩) ⟨63,37⟩ ⟨-1840346172,973224172⟩ (picked vs1 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject1 : ∀ i j, Arrives (picked vs1 i).w (picked vs1 j) → i=j := by
  apply injectTags _ (⟨10,30,38⟩ : Place 101) (⟨91,52,31⟩ : Place 101) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc1 : ∀ i : Fin 25, (test left ⟨63,37⟩ ⟨-1840346172,973224172⟩ (picked vs1 i).w && test right ⟨63,37⟩ ⟨-1840346172,973224172⟩ (picked vs1 i).w) = true → i.val ∈ [] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny0 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨1,0⟩:G) ⟨63,37⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (1 : Cb (⟨1,0⟩:G) ⟨63,37⟩) ⟨63,37⟩ ⟨-1840346172,973224172⟩ := by
  apply noExit φ S _ _ _ vs0 [] inject0 pre0 loc0
  intro i hi
  simp at hi
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny1 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨1,0⟩:G) ⟨63,37⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (obj ⟨1,0⟩ ⟨63,37⟩ ⟨0,2⟩ ⟨-1840346172,973224172⟩) ⟨63,37⟩ ⟨-1840346172,973224172⟩ := by
  apply noExit φ S _ _ _ vs1 [] inject1 pre1 loc1
  intro i hi
  simp at hi
end F136
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma done136 (clh : Squarefree ((⟨1,0⟩:G)*⟨63,37⟩) → Short ⟨1,0⟩ ⟨63,37⟩) : ¬ bad ⟨63,37⟩ := by
  have he : Squarefree (⟨1,0⟩:G) := (by exact IsUnit.squarefree (Zsqrtd.norm_eq_one_iff.mp (by decide)))
  have hf : Squarefree (⟨63,37⟩:G) := (sfTwo ⟨1,-1⟩ ⟨13,50⟩ (by decide) (cp (by decide)) (by decide) (sfTwo ⟨4,1⟩ ⟨6,11⟩ (by decide) (cp (by decide)) (by decide) (sfPrime (by decide))))
  have hp : IsCoprime (⟨1,0⟩:G) ⟨63,37⟩ := (cp (by decide))
  have hh := clh (squarefree_mul_iff.mpr ⟨hp.isRelPrime,he,hf⟩)
  obtain ⟨K,_,_,φ,S⟩ := construct (by decide) he hf hp
    (lower hh (mul_ne_zero he.ne_zero hf.ne_zero))
  apply splitCase (e:=⟨1,0⟩) (f:=⟨63,37⟩) _ ⟨1,0⟩ ⟨0,2⟩ (by decide) (by decide)
    (by unfold multiple;decide)
  · exact F136.deny0 φ S
  · right; right; exact F136.deny1 φ S
namespace F137
def vs0 : List (Rep ⟨1,0⟩ ⟨73,3⟩) := [⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-222,1343⟩,⟨-6,81⟩,⟨-25,313⟩⟩,⟨-16,-9⟩,⟨⟨-222,1343⟩,⟨-6,81⟩,⟨-25,313⟩⟩,⟨0,-8⟩⟩,⟨⟨⟨-6678,-1107⟩,⟨204,-289⟩,⟨482,1457⟩⟩,⟨-74,-35⟩,⟨⟨-6678,-1107⟩,⟨204,-289⟩,⟨482,1457⟩⟩,⟨30,-11⟩⟩,⟨⟨⟨-2026,-7931⟩,⟨-136,-488⟩,⟨-568,-1995⟩⟩,⟨45,-86⟩,⟨⟨-2026,-7931⟩,⟨-136,-488⟩,⟨-568,-1995⟩⟩,⟨5,40⟩⟩,⟨⟨⟨-91,-52⟩,⟨17,12⟩,⟨-84,-56⟩⟩,⟨-23,30⟩,⟨⟨-91,-52⟩,⟨17,12⟩,⟨-84,-56⟩⟩,⟨4,-6⟩⟩,⟨⟨⟨-2463,11556⟩,⟨-198,-211⟩,⟨2518,647⟩⟩,⟨155,-2⟩,⟨⟨-2463,11556⟩,⟨-198,-211⟩,⟨2518,647⟩⟩,⟨25,-23⟩⟩,⟨⟨⟨3865,-4202⟩,⟨133,267⟩,⟨-1418,-221⟩⟩,⟨54,85⟩,⟨⟨3865,-4202⟩,⟨133,267⟩,⟨-1418,-221⟩⟩,⟨20,-38⟩⟩,⟨⟨⟨1402,-3007⟩,⟨10,-115⟩,⟨398,-362⟩⟩,⟨20,-1⟩,⟨⟨1402,-3007⟩,⟨10,-115⟩,⟨398,-362⟩⟩,⟨-11,3⟩⟩,⟨⟨⟨15189,-19950⟩,⟨609,1299⟩,⟨-6016,-666⟩⟩,⟨89,-6⟩,⟨⟨15189,-19950⟩,⟨609,1299⟩,⟨-6016,-666⟩⟩,⟨-26,38⟩⟩,⟨⟨⟨-8012,-13721⟩,⟨-540,-638⟩,⟨-1608,-2752⟩⟩,⟨20,-23⟩,⟨⟨-8012,-13721⟩,⟨-540,-638⟩,⟨-1608,-2752⟩⟩,⟨-10,12⟩⟩,⟨⟨⟨2524,-9787⟩,⟨397,887⟩,⟨-3142,-1232⟩⟩,⟨20,-289⟩,⟨⟨2524,-9787⟩,⟨397,887⟩,⟨-3142,-1232⟩⟩,⟨-37,-75⟩⟩,⟨⟨⟨1550,2393⟩,⟨-149,10⟩,⟨330,-496⟩⟩,⟨0,67⟩,⟨⟨1550,2393⟩,⟨-149,10⟩,⟨330,-496⟩⟩,⟨-4,30⟩⟩,⟨⟨⟨175,-772⟩,⟨67,215⟩,⟨-789,557⟩⟩,⟨5,42⟩,⟨⟨175,-772⟩,⟨67,215⟩,⟨-789,557⟩⟩,⟨-3,9⟩⟩,⟨⟨⟨-3365,846⟩,⟨-42,-147⟩,⟨961,372⟩⟩,⟨5,-84⟩,⟨⟨-3365,846⟩,⟨-42,-147⟩,⟨961,372⟩⟩,⟨15,-18⟩⟩,⟨⟨⟨-85,200⟩,⟨12,-23⟩,⟨-99,383⟩⟩,⟨-77,-40⟩,⟨⟨-85,200⟩,⟨12,-23⟩,⟨-99,383⟩⟩,⟨7,-46⟩⟩,⟨⟨⟨1512,773⟩,⟨-49,13⟩,⟨-96,-296⟩⟩,⟨28,-65⟩,⟨⟨1512,773⟩,⟨-49,13⟩,⟨-96,-296⟩⟩,⟨-2,8⟩⟩,⟨⟨⟨-1252,1467⟩,⟨-43,116⟩,⟨-127,326⟩⟩,⟨24,-31⟩,⟨⟨-1252,1467⟩,⟨-43,116⟩,⟨-127,326⟩⟩,⟨-8,-6⟩⟩,⟨⟨⟨-1099,1806⟩,⟨149,8⟩,⟨-360,-480⟩⟩,⟨17,-40⟩,⟨⟨-1099,1806⟩,⟨149,8⟩,⟨-360,-480⟩⟩,⟨-6,-14⟩⟩,⟨⟨⟨-2019,-2982⟩,⟨-61,233⟩,⟨626,-273⟩⟩,⟨26,101⟩,⟨⟨-2019,-2982⟩,⟨-61,233⟩,⟨626,-273⟩⟩,⟨48,-72⟩⟩,⟨⟨⟨76024,55221⟩,⟨-4884,2376⟩,⟨2109,-22631⟩⟩,⟨8,175⟩,⟨⟨76024,55221⟩,⟨-4884,2376⟩,⟨2109,-22631⟩⟩,⟨120,-58⟩⟩,⟨⟨⟨-303,-480⟩,⟨-29,-19⟩,⟨-72,-17⟩⟩,⟨16,-39⟩,⟨⟨-303,-480⟩,⟨-29,-19⟩,⟨-72,-17⟩⟩,⟨-15,9⟩⟩,⟨⟨⟨1353,1700⟩,⟨-76,-25⟩,⟨382,-269⟩⟩,⟨87,22⟩,⟨⟨1353,1700⟩,⟨-76,-25⟩,⟨382,-269⟩⟩,⟨14,5⟩⟩,⟨⟨⟨-6123,-9332⟩,⟨-129,1110⟩,⟨5267,68⟩⟩,⟨287,-12⟩,⟨⟨-6123,-9332⟩,⟨-129,1110⟩,⟨5267,68⟩⟩,⟨28,-128⟩⟩,⟨⟨⟨7083,-7194⟩,⟨313,622⟩,⟨-2446,-602⟩⟩,⟨171,76⟩,⟨⟨7083,-7194⟩,⟨313,622⟩,⟨-2446,-602⟩⟩,⟨5,-54⟩⟩,⟨⟨⟨-2801,-10298⟩,⟨-1421,447⟩,⟨225,4392⟩⟩,⟨-230,-131⟩,⟨⟨-2801,-10298⟩,⟨-1421,447⟩,⟨225,4392⟩⟩,⟨-4,-63⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre0 : ∀ i, prepared (1 : Cb (⟨1,0⟩:G) ⟨73,3⟩) ⟨73,3⟩ ⟨2038089628,424535028⟩ (picked vs0 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject0 : ∀ i j, Arrives (picked vs0 i).w (picked vs0 j) → i=j := by
  apply injectTags _ (⟨9,16,37⟩ : Place 41) (⟨32,31,20⟩ : Place 41) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc0 : ∀ i : Fin 25, (test left ⟨73,3⟩ ⟨2038089628,424535028⟩ (picked vs0 i).w && test right ⟨73,3⟩ ⟨2038089628,424535028⟩ (picked vs0 i).w) = true → i.val ∈ [] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny0 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨1,0⟩:G) ⟨73,3⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (1 : Cb (⟨1,0⟩:G) ⟨73,3⟩) ⟨73,3⟩ ⟨2038089628,424535028⟩ := by
  apply noExit φ S _ _ _ vs0 [] inject0 pre0 loc0
  intro i hi
  simp at hi
end F137
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma done137 (clh : Squarefree ((⟨1,0⟩:G)*⟨73,3⟩) → Short ⟨1,0⟩ ⟨73,3⟩) : ¬ bad ⟨73,3⟩ := by
  have he : Squarefree (⟨1,0⟩:G) := (by exact IsUnit.squarefree (Zsqrtd.norm_eq_one_iff.mp (by decide)))
  have hf : Squarefree (⟨73,3⟩:G) := (sfTwo ⟨1,-1⟩ ⟨35,38⟩ (by decide) (cp (by decide)) (by decide) (sfTwo ⟨4,-1⟩ ⟨6,11⟩ (by decide) (cp (by decide)) (by decide) (sfPrime (by decide))))
  have hp : IsCoprime (⟨1,0⟩:G) ⟨73,3⟩ := (cp (by decide))
  have hh := clh (squarefree_mul_iff.mpr ⟨hp.isRelPrime,he,hf⟩)
  obtain ⟨K,_,_,φ,S⟩ := construct (by decide) he hf hp
    (lower hh (mul_ne_zero he.ne_zero hf.ne_zero))
  apply splitCase (e:=⟨1,0⟩) (f:=⟨73,3⟩) _ ⟨1,0⟩ ⟨1,0⟩ (by decide) (by decide)
    (by unfold multiple;decide)
  · exact F137.deny0 φ S
  · right;left;unfold multiple;decide
namespace F138
def vs0 : List (Rep ⟨1,0⟩ ⟨53,51⟩) := [⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨1965,1098⟩,⟨-48,40⟩,⟨209,-419⟩⟩,⟨-71,-54⟩,⟨⟨1965,1098⟩,⟨-48,40⟩,⟨209,-419⟩⟩,⟨-43,-27⟩⟩,⟨⟨⟨-21079,25156⟩,⟨76,-223⟩,⟨-8384,-185⟩⟩,⟨-107,272⟩,⟨⟨-21079,25156⟩,⟨76,-223⟩,⟨-8384,-185⟩⟩,⟨-17,56⟩⟩,⟨⟨⟨676,-87⟩,⟨63,10⟩,⟨21,85⟩⟩,⟨28,-45⟩,⟨⟨676,-87⟩,⟨63,10⟩,⟨21,85⟩⟩,⟨9,15⟩⟩,⟨⟨⟨2741,-6732⟩,⟨-362,210⟩,⟨1417,1018⟩⟩,⟨28,-115⟩,⟨⟨2741,-6732⟩,⟨-362,210⟩,⟨1417,1018⟩⟩,⟨13,43⟩⟩,⟨⟨⟨1410,-38881⟩,⟨-1272,1884⟩,⟨8758,2807⟩⟩,⟨-43,180⟩,⟨⟨1410,-38881⟩,⟨-1272,1884⟩,⟨8758,2807⟩⟩,⟨11,-68⟩⟩,⟨⟨⟨-15914,19195⟩,⟨-165,979⟩,⟨-4785,3570⟩⟩,⟨-145,338⟩,⟨⟨-15914,19195⟩,⟨-165,979⟩,⟨-4785,3570⟩⟩,⟨64,-212⟩⟩,⟨⟨⟨-1638,-2533⟩,⟨181,-168⟩,⟨104,796⟩⟩,⟨94,-29⟩,⟨⟨-1638,-2533⟩,⟨181,-168⟩,⟨104,796⟩⟩,⟨-10,11⟩⟩,⟨⟨⟨-4401,-764⟩,⟨-94,-259⟩,⟨1171,1058⟩⟩,⟨59,16⟩,⟨⟨-4401,-764⟩,⟨-94,-259⟩,⟨1171,1058⟩⟩,⟨7,-6⟩⟩,⟨⟨⟨6169,5386⟩,⟨-326,-236⟩,⟨-542,2535⟩⟩,⟨-238,-73⟩,⟨⟨6169,5386⟩,⟨-326,-236⟩,⟨-542,2535⟩⟩,⟨-18,-129⟩⟩,⟨⟨⟨-2082,987⟩,⟨25,25⟩,⟨22,672⟩⟩,⟨42,-7⟩,⟨⟨-2082,987⟩,⟨25,25⟩,⟨22,672⟩⟩,⟨-16,1⟩⟩,⟨⟨⟨-1164,2899⟩,⟨145,-115⟩,⟨-695,-482⟩⟩,⟨-45,52⟩,⟨⟨-1164,2899⟩,⟨145,-115⟩,⟨-695,-482⟩⟩,⟨20,8⟩⟩,⟨⟨⟨-6262,-7177⟩,⟨1066,-396⟩,⟨1073,4366⟩⟩,⟨-289,64⟩,⟨⟨-6262,-7177⟩,⟨1066,-396⟩,⟨1073,4366⟩⟩,⟨-143,-145⟩⟩,⟨⟨⟨-426,-2059⟩,⟨-49,66⟩,⟨382,-88⟩⟩,⟨4,-69⟩,⟨⟨-426,-2059⟩,⟨-49,66⟩,⟨382,-88⟩⟩,⟨-14,-1⟩⟩,⟨⟨⟨-6569,906⟩,⟨-287,250⟩,⟨-1442,659⟩⟩,⟨29,74⟩,⟨⟨-6569,906⟩,⟨-287,250⟩,⟨-1442,659⟩⟩,⟨-30,49⟩⟩,⟨⟨⟨229,0⟩,⟨19,-19⟩,⟨20,-6⟩⟩,⟨-27,28⟩,⟨⟨229,0⟩,⟨19,-19⟩,⟨20,-6⟩⟩,⟨-4,-12⟩⟩,⟨⟨⟨335,-248⟩,⟨18,7⟩,⟨-128,30⟩⟩,⟨-1,-10⟩,⟨⟨335,-248⟩,⟨18,7⟩,⟨-128,30⟩⟩,⟨5,-4⟩⟩,⟨⟨⟨-320,-2703⟩,⟨130,1⟩,⟨-502,429⟩⟩,⟨6,-1⟩,⟨⟨-320,-2703⟩,⟨130,1⟩,⟨-502,429⟩⟩,⟨1,0⟩⟩,⟨⟨⟨-367,80⟩,⟨7,-20⟩,⟨94,63⟩⟩,⟨-25,-24⟩,⟨⟨-367,80⟩,⟨7,-20⟩,⟨94,63⟩⟩,⟨-11,9⟩⟩,⟨⟨⟨-454,-887⟩,⟨-50,-4⟩,⟨-154,-82⟩⟩,⟨50,19⟩,⟨⟨-454,-887⟩,⟨-50,-4⟩,⟨-154,-82⟩⟩,⟨-16,2⟩⟩,⟨⟨⟨5581,288⟩,⟨263,190⟩,⟨1863,557⟩⟩,⟨-123,148⟩,⟨⟨5581,288⟩,⟨263,190⟩,⟨1863,557⟩⟩,⟨117,9⟩⟩,⟨⟨⟨4842,4513⟩,⟨98,19⟩,⟨293,1609⟩⟩,⟨-126,119⟩,⟨⟨4842,4513⟩,⟨98,19⟩,⟨293,1609⟩⟩,⟨-117,32⟩⟩,⟨⟨⟨-950,2113⟩,⟨-108,-43⟩,⟨509,-258⟩⟩,⟨26,45⟩,⟨⟨-950,2113⟩,⟨-108,-43⟩,⟨509,-258⟩⟩,⟨8,15⟩⟩,⟨⟨⟨-1872,-4293⟩,⟨-37,262⟩,⟨1033,-125⟩⟩,⟨22,63⟩,⟨⟨-1872,-4293⟩,⟨-37,262⟩,⟨1033,-125⟩⟩,⟨-27,37⟩⟩,⟨⟨⟨-1074,1981⟩,⟨59,-109⟩,⟨-297,-99⟩⟩,⟨-52,-63⟩,⟨⟨-1074,1981⟩,⟨59,-109⟩,⟨-297,-99⟩⟩,⟨-26,-9⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre0 : ∀ i, prepared (1 : Cb (⟨1,0⟩:G) ⟨53,51⟩) ⟨53,51⟩ ⟨-1661317012,-1369068684⟩ (picked vs0 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject0 : ∀ i j, Arrives (picked vs0 i).w (picked vs0 j) → i=j := by
  apply injectTags _ (⟨32,10,25⟩ : Place 41) (⟨19,16,177⟩ : Place 181) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc0 : ∀ i : Fin 25, (test left ⟨53,51⟩ ⟨-1661317012,-1369068684⟩ (picked vs0 i).w && test right ⟨53,51⟩ ⟨-1661317012,-1369068684⟩ (picked vs0 i).w) = true → i.val ∈ [] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny0 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨1,0⟩:G) ⟨53,51⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (1 : Cb (⟨1,0⟩:G) ⟨53,51⟩) ⟨53,51⟩ ⟨-1661317012,-1369068684⟩ := by
  apply noExit φ S _ _ _ vs0 [] inject0 pre0 loc0
  intro i hi
  simp at hi
end F138
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma done138 (clh : Squarefree ((⟨1,0⟩:G)*⟨53,51⟩) → Short ⟨1,0⟩ ⟨53,51⟩) : ¬ bad ⟨53,51⟩ := by
  have he : Squarefree (⟨1,0⟩:G) := (by exact IsUnit.squarefree (Zsqrtd.norm_eq_one_iff.mp (by decide)))
  have hf : Squarefree (⟨53,51⟩:G) := (sfTwo ⟨1,-1⟩ ⟨1,52⟩ (by decide) (cp (by decide)) (by decide) (sfTwo ⟨2,-1⟩ ⟨-10,21⟩ (by decide) (cp (by decide)) (by decide) (sfPrime (by decide))))
  have hp : IsCoprime (⟨1,0⟩:G) ⟨53,51⟩ := (cp (by decide))
  have hh := clh (squarefree_mul_iff.mpr ⟨hp.isRelPrime,he,hf⟩)
  obtain ⟨K,_,_,φ,S⟩ := construct (by decide) he hf hp
    (lower hh (mul_ne_zero he.ne_zero hf.ne_zero))
  apply splitCase (e:=⟨1,0⟩) (f:=⟨53,51⟩) _ ⟨1,0⟩ ⟨2,0⟩ (by decide) (by decide)
    (by unfold multiple;decide)
  · exact F138.deny0 φ S
  · right;left;unfold multiple;decide
end ST.Cb
