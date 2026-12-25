import Conjectures.GaussianBeal.SeventeenFour.Common

namespace SF
open NumberField
open NumberField.Units
namespace Cb

namespace F22
def vs0 : List (Rep ⟨1,0⟩ ⟨1,-4⟩) := [⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨71,53⟩,⟨-30,-18⟩,⟨32,-49⟩⟩,⟨2,3⟩,⟨⟨71,53⟩,⟨-30,-18⟩,⟨32,-49⟩⟩,⟨0,1⟩⟩,⟨⟨⟨37,68⟩,⟨28,-4⟩,⟨-43,-19⟩⟩,⟨3,-2⟩,⟨⟨37,68⟩,⟨28,-4⟩,⟨-43,-19⟩⟩,⟨1,1⟩⟩,⟨⟨⟨47,41⟩,⟨7,-7⟩,⟨22,-1⟩⟩,⟨12,5⟩,⟨⟨47,41⟩,⟨7,-7⟩,⟨22,-1⟩⟩,⟨-2,0⟩⟩,⟨⟨⟨-9,261⟩,⟨-13,-101⟩,⟨163,-8⟩⟩,⟨1,0⟩,⟨⟨-9,261⟩,⟨-13,-101⟩,⟨163,-8⟩⟩,⟨0,0⟩⟩,⟨⟨⟨3,1⟩,⟨-1,0⟩,⟨0,-2⟩⟩,⟨-1,0⟩,⟨⟨3,1⟩,⟨-1,0⟩,⟨0,-2⟩⟩,⟨0,0⟩⟩,⟨⟨⟨5,59⟩,⟨5,-5⟩,⟨-42,1⟩⟩,⟨-8,-5⟩,⟨⟨5,59⟩,⟨5,-5⟩,⟨-42,1⟩⟩,⟨0,2⟩⟩,⟨⟨⟨24,37⟩,⟨-6,-10⟩,⟨25,-9⟩⟩,⟨-6,1⟩,⟨⟨24,37⟩,⟨-6,-10⟩,⟨25,-9⟩⟩,⟨1,-3⟩⟩,⟨⟨⟨-12,-301⟩,⟨21,99⟩,⟨-170,40⟩⟩,⟨12,5⟩,⟨⟨-12,-301⟩,⟨21,99⟩,⟨-170,40⟩⟩,⟨4,2⟩⟩,⟨⟨⟨43,1⟩,⟨0,9⟩,⟨16,28⟩⟩,⟨-2,-3⟩,⟨⟨43,1⟩,⟨0,9⟩,⟨16,28⟩⟩,⟨1,1⟩⟩,⟨⟨⟨-24,-10⟩,⟨10,2⟩,⟨-5,16⟩⟩,⟨-1,0⟩,⟨⟨-24,-10⟩,⟨10,2⟩,⟨-5,16⟩⟩,⟨0,0⟩⟩,⟨⟨⟨56,-43⟩,⟨-17,-15⟩,⟨-6,24⟩⟩,⟨-8,-5⟩,⟨⟨56,-43⟩,⟨-17,-15⟩,⟨-6,24⟩⟩,⟨-3,-5⟩⟩,⟨⟨⟨15,-19⟩,⟨-6,10⟩,⟨-9,-12⟩⟩,⟨5,2⟩,⟨⟨15,-19⟩,⟨-6,10⟩,⟨-9,-12⟩⟩,⟨1,3⟩⟩,⟨⟨⟨217,-125⟩,⟨-77,64⟩,⟨-93,-127⟩⟩,⟨3,-2⟩,⟨⟨217,-125⟩,⟨-77,64⟩,⟨-93,-127⟩⟩,⟨3,1⟩⟩,⟨⟨⟨18,10⟩,⟨4,-6⟩,⟨-14,5⟩⟩,⟨2,3⟩,⟨⟨18,10⟩,⟨4,-6⟩,⟨-14,5⟩⟩,⟨-1,-1⟩⟩,⟨⟨⟨-2,-42⟩,⟨12,-11⟩,⟨10,-24⟩⟩,⟨0,-1⟩,⟨⟨-2,-42⟩,⟨12,-11⟩,⟨10,-24⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-12,-28⟩,⟨-7,-20⟩,⟨-6,-2⟩⟩,⟨9,-4⟩,⟨⟨-12,-28⟩,⟨-7,-20⟩,⟨-6,-2⟩⟩,⟨5,-2⟩⟩,⟨⟨⟨-373,-7⟩,⟨-82,-83⟩,⟨-158,-112⟩⟩,⟨2,3⟩,⟨⟨-373,-7⟩,⟨-82,-83⟩,⟨-158,-112⟩⟩,⟨-1,0⟩⟩,⟨⟨⟨24,-16⟩,⟨-5,-8⟩,⟨1,19⟩⟩,⟨1,6⟩,⟨⟨24,-16⟩,⟨-5,-8⟩,⟨1,19⟩⟩,⟨-3,0⟩⟩,⟨⟨⟨-54,13⟩,⟨-15,-13⟩,⟨-31,-5⟩⟩,⟨0,-1⟩,⟨⟨-54,13⟩,⟨-15,-13⟩,⟨-31,-5⟩⟩,⟨0,0⟩⟩,⟨⟨⟨0,4⟩,⟨-1,1⟩,⟨-1,2⟩⟩,⟨1,0⟩,⟨⟨0,4⟩,⟨-1,1⟩,⟨-1,2⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-41,69⟩,⟨-36,11⟩,⟨-35,45⟩⟩,⟨8,7⟩,⟨⟨-41,69⟩,⟨-36,11⟩,⟨-35,45⟩⟩,⟨2,-1⟩⟩,⟨⟨⟨16,86⟩,⟨14,8⟩,⟨-38,-7⟩⟩,⟨2,3⟩,⟨⟨16,86⟩,⟨14,8⟩,⟨-38,-7⟩⟩,⟨0,-2⟩⟩,⟨⟨⟨13,37⟩,⟨-3,12⟩,⟨3,15⟩⟩,⟨-7,-2⟩,⟨⟨13,37⟩,⟨-3,12⟩,⟨3,15⟩⟩,⟨-2,1⟩⟩,⟨⟨⟨-30,0⟩,⟨12,-5⟩,⟨5,15⟩⟩,⟨0,1⟩,⟨⟨-30,0⟩,⟨12,-5⟩,⟨5,15⟩⟩,⟨0,0⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma pre0 : ∀ i, prepared (1 : Cb (⟨1,0⟩:G) ⟨1,-4⟩) ⟨32,8⟩ ⟨-52953088,-146931712⟩ (picked vs0 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma inject0 : ∀ i j, Arrives (picked vs0 i).w (picked vs0 j) → i=j := by
  apply injectTags _ (⟨9,21,12⟩ : Place 41) (⟨32,10,16⟩ : Place 41) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma loc0 : ∀ i : Fin 25, (test left ⟨32,8⟩ ⟨-52953088,-146931712⟩ (picked vs0 i).w && test right ⟨32,8⟩ ⟨-52953088,-146931712⟩ (picked vs0 i).w) = true → i.val ∈ [7, 9, 10, 18] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma cut7 : Reject ⟨32,8⟩ ⟨-52953088,-146931712⟩ (3*(picked vs0 7).t) (picked vs0 7).w := by
  apply rejectLarge _ _ _ ⟨146931712,-52953088⟩ ⟨146931712,-52953088⟩ _ ⟨⟨47664918,8998041⟩,⟨-21242264,-51713706⟩,⟨71860441,38509639⟩⟩ 7672
  case ho => exact fixLost ((⟨1,-1⟩:G)^34*(⟨4,1⟩:G)^5) ((⟨1,-1⟩:G)^34*(⟨4,1⟩:G)^5) (by decide) (by decide) (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^34) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=17) (n:=7) (j:=1395151488) (m:=(⟨4,1⟩:G)^5) (by decide) (by decide) (by decide) ⟨4,1⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-346,33⟩ (by decide)))
  case cut => exact (rule _ _ _ ⟨⟨-141,-433⟩,⟨-25,-165⟩,⟨187,-20⟩⟩ ⟨⟨300,164⟩,⟨-277,144⟩,⟨133,-225⟩⟩ ⟨⟨287,-203⟩,⟨-369,-504⟩,⟨-139,-34⟩⟩ ⟨45,-61⟩ ⟨244,161⟩ ⟨-101,65⟩ (by decide +kernel))
  case hb => exact cpCert ⟨-49676287,-41025536⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma cut9 : Reject ⟨32,8⟩ ⟨-52953088,-146931712⟩ (3*(picked vs0 9).t) (picked vs0 9).w := by
  apply rejectLarge _ _ _ ⟨146931712,-52953088⟩ ⟨146931712,-52953088⟩ _ ⟨⟨-40147305,48558381⟩,⟨38325066,-15029847⟩,⟨-32997810,53848492⟩⟩ 8933
  case ho => exact fixLost ((⟨1,-1⟩:G)^34*(⟨4,1⟩:G)^5) ((⟨1,-1⟩:G)^34*(⟨4,1⟩:G)^5) (by decide) (by decide) (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^34) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=17) (n:=7) (j:=1395151488) (m:=(⟨4,1⟩:G)^5) (by decide) (by decide) (by decide) ⟨4,1⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-346,33⟩ (by decide)))
  case cut => exact (rule _ _ _ ⟨⟨31,358⟩,⟨121,63⟩,⟨159,-412⟩⟩ ⟨⟨-133,269⟩,⟨88,528⟩,⟨-68,81⟩⟩ ⟨⟨301,-352⟩,⟨-269,5⟩,⟨172,-45⟩⟩ ⟨2,68⟩ ⟨19,-25⟩ ⟨-146,245⟩ (by decide +kernel))
  case hb => exact cpCert ⟨-49676287,-41025536⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma cut10 : Reject ⟨32,8⟩ ⟨-52953088,-146931712⟩ (3*(picked vs0 10).t) (picked vs0 10).w := by
  apply rejectLarge _ _ _ ⟨146931712,-52953088⟩ ⟨146931712,-52953088⟩ _ ⟨⟨-53396496,-63080350⟩,⟨3741098,70389686⟩,⟨-53962069,-27441416⟩⟩ 4179
  case ho => exact fixLost ((⟨1,-1⟩:G)^34*(⟨4,1⟩:G)^5) ((⟨1,-1⟩:G)^34*(⟨4,1⟩:G)^5) (by decide) (by decide) (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^34) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=17) (n:=7) (j:=1395151488) (m:=(⟨4,1⟩:G)^5) (by decide) (by decide) (by decide) ⟨4,1⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-346,33⟩ (by decide)))
  case cut => exact (rule _ _ _ ⟨⟨16,-280⟩,⟨-274,41⟩,⟨46,294⟩⟩ ⟨⟨310,233⟩,⟨-193,102⟩,⟨80,-358⟩⟩ ⟨⟨-139,47⟩,⟨101,542⟩,⟨-176,452⟩⟩ ⟨-53,-171⟩ ⟨-83,-221⟩ ⟨-24,-37⟩ (by decide +kernel))
  case hb => exact cpCert ⟨1,0⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma cut18 : Reject ⟨32,8⟩ ⟨-52953088,-146931712⟩ (3*(picked vs0 18).t) (picked vs0 18).w := by
  apply rejectLarge _ _ _ ⟨146931712,-52953088⟩ ⟨146931712,-52953088⟩ _ ⟨⟨67691808,50856982⟩,⟨26807345,-31458018⟩,⟨16122539,43741297⟩⟩ 6722
  case ho => exact fixLost ((⟨1,-1⟩:G)^34*(⟨4,1⟩:G)^5) ((⟨1,-1⟩:G)^34*(⟨4,1⟩:G)^5) (by decide) (by decide) (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^34) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=17) (n:=7) (j:=1395151488) (m:=(⟨4,1⟩:G)^5) (by decide) (by decide) (by decide) ⟨4,1⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-346,33⟩ (by decide)))
  case cut => exact (rule _ _ _ ⟨⟨-42,191⟩,⟨42,-92⟩,⟨226,-258⟩⟩ ⟨⟨-176,-219⟩,⟨177,355⟩,⟨-338,-253⟩⟩ ⟨⟨291,644⟩,⟨43,187⟩,⟨-97,110⟩⟩ ⟨-24,78⟩ ⟨209,-188⟩ ⟨-204,332⟩ (by decide +kernel))
  case hb => exact cpCert ⟨-49676287,-41025536⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma deny0 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨1,0⟩:G) ⟨1,-4⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (1 : Cb (⟨1,0⟩:G) ⟨1,-4⟩) ⟨32,8⟩ ⟨-52953088,-146931712⟩ := by
  apply noExit φ S _ _ _ vs0 [7, 9, 10, 18] inject0 pre0 loc0
  intro i hi
  simp at hi
  rcases hi with hi|hi|hi|hi
  · obtain rfl : i = 7 := by omega
    exact cut7
  · obtain rfl : i = 9 := by omega
    exact cut9
  · obtain rfl : i = 10 := by omega
    exact cut10
  · obtain rfl : i = 18 := by omega
    exact cut18
end F22

set_option maxRecDepth 18000 in
set_option maxHeartbeats 12000000 in
def L22 : Deck := (848181868704409171509991790389660311897003086467609218597558521805663679284499061919988751500105477524099286195726350345569004016930237296989622107573222790329574388015970497647704939275272568988571137750322903251714989288027240127266816000 + ((151838024037457079556214842051283904469810687591396279083414252556679256035307003586802727453723303005929340029159414995949127049032368521298857950044923971759463647839466595558086074168431995781123) <<< 800),27)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
lemma rows22n0 : Steps ⟨1,0⟩ ⟨1,-4⟩ L22 3 28 :=
  checked [140185593545345,141285105106815,143488406486402,140189888446849,142380338609278,141293695041152,137995160157572,141285105107327,142393189891202,142384616735102,139090376818813,140189888446080,141298006851460,142384599957377,140181315223170,141289400008830,986809546931837,985718625173890,984610523545729,5770780344352897,5770784639320451,5770788934222462,2111609942082178,2111609942081917,2110506135486851] (by decide +kernel)
lemma steps22 : Steps ⟨1,0⟩ ⟨1,-4⟩ L22 3 (L22.2+1) := rows22n0
set_option maxRecDepth 30000 in
set_option maxHeartbeats 200000000 in
lemma rank22 : matrixOK ⟨1,0⟩ ⟨1,-4⟩ L22 (0, 1) (0, 2) := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
def idx22 : List ℕ := [3,4,8,369184778,27,0,0,0,0,0,0,0,0,0,0,0,19,117465093,9,25,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11,436269070,0,0,0,0,0,0,0,0,0,0,0,0,0,0,20,23,0,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,24,18,0,0,0,0,0,0,0,0,0,0,0,0,0,12,17,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 200000000 in
lemma visited22 : visit ⟨1,0⟩ ⟨1,-4⟩ L22 pool idx22 := by decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 10000000 in
lemma field22 (sq : Squarefree ((⟨1,0⟩:G)*⟨1,-4⟩)) : Short ⟨1,0⟩ ⟨1,-4⟩ := by
  apply checkedClass _ _ ⟨0,-1⟩ L22 idx22 (0, 1) (0, 2) sq (by unfold multiple;decide)
    (by decide) (by decide) rank22 steps22 visited22
  left; decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma done22 : ¬ bad ⟨32,8⟩ := by
  have he : Squarefree (⟨1,0⟩:G) := (by exact IsUnit.squarefree (Zsqrtd.norm_eq_one_iff.mp (by decide)))
  have hf : Squarefree (⟨1,-4⟩:G) := (sfPrime (by decide))
  have hp : IsCoprime (⟨1,0⟩:G) ⟨1,-4⟩ := (cp (by decide))
  have hh := field22 (squarefree_mul_iff.mpr ⟨hp.isRelPrime,he,hf⟩)
  obtain ⟨K,_,_,φ,S⟩ := construct (by decide) he hf hp
    (lower hh (mul_ne_zero he.ne_zero hf.ne_zero))
  apply splitCase (e:=⟨1,0⟩) (f:=⟨1,-4⟩) _ ⟨-4,0⟩ ⟨2,1⟩ (by decide) (by decide)
    (by unfold multiple;decide)
  · exact F22.deny0 φ S
  · right;left;unfold multiple;decide

end Cb
end SF
