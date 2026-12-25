import Mathlib
import Conjectures.GaussianBeal.SeventeenTwice.STLocal
namespace ST.Cb
open NumberField
namespace F200
def vs0 : List (Rep ⟨2,-1⟩ ⟨-1,17⟩) := [⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-251,10⟩,⟨-55,-39⟩,⟨-227,1⟩⟩,⟨-61,0⟩,⟨⟨-251,10⟩,⟨-55,-39⟩,⟨-227,1⟩⟩,⟨34,30⟩⟩,⟨⟨⟨-900,-361⟩,⟨-3,-112⟩,⟨81,205⟩⟩,⟨0,1⟩,⟨⟨-900,-361⟩,⟨-3,-112⟩,⟨81,205⟩⟩,⟨0,0⟩⟩,⟨⟨⟨10,121⟩,⟨1,-14⟩,⟨-26,-6⟩⟩,⟨0,-1⟩,⟨⟨10,121⟩,⟨1,-14⟩,⟨-26,-6⟩⟩,⟨0,0⟩⟩,⟨⟨⟨954,-1495⟩,⟨13,90⟩,⟨-529,676⟩⟩,⟨14,145⟩,⟨⟨954,-1495⟩,⟨13,90⟩,⟨-529,676⟩⟩,⟨47,33⟩⟩,⟨⟨⟨-1796,821⟩,⟨-47,221⟩,⟨-350,279⟩⟩,⟨-13,-8⟩,⟨⟨-1796,821⟩,⟨-47,221⟩,⟨-350,279⟩⟩,⟨0,-3⟩⟩,⟨⟨⟨-2848,35⟩,⟨-201,-574⟩,⟨1003,429⟩⟩,⟨-42,-5⟩,⟨⟨-2848,35⟩,⟨-201,-574⟩,⟨1003,429⟩⟩,⟨9,3⟩⟩,⟨⟨⟨-319,-24⟩,⟨80,-11⟩,⟨93,-124⟩⟩,⟨3,32⟩,⟨⟨-319,-24⟩,⟨80,-11⟩,⟨93,-124⟩⟩,⟨-2,13⟩⟩,⟨⟨⟨-434,791⟩,⟨144,-46⟩,⟨37,-130⟩⟩,⟨-17,12⟩,⟨⟨-434,791⟩,⟨144,-46⟩,⟨37,-130⟩⟩,⟨1,10⟩⟩,⟨⟨⟨-856,-1339⟩,⟨110,-144⟩,⟨-88,329⟩⟩,⟨-3,-8⟩,⟨⟨-856,-1339⟩,⟨110,-144⟩,⟨-88,329⟩⟩,⟨0,-3⟩⟩,⟨⟨⟨-2707,4802⟩,⟨-710,-250⟩,⟨1095,76⟩⟩,⟨-64,-29⟩,⟨⟨-2707,4802⟩,⟨-710,-250⟩,⟨1095,76⟩⟩,⟨27,14⟩⟩,⟨⟨⟨728,-2843⟩,⟨-119,375⟩,⟨633,122⟩⟩,⟨-9,-94⟩,⟨⟨728,-2843⟩,⟨-119,375⟩,⟨633,122⟩⟩,⟨22,-52⟩⟩,⟨⟨⟨-285,852⟩,⟨-102,-12⟩,⟨191,-82⟩⟩,⟨30,-23⟩,⟨⟨-285,852⟩,⟨-102,-12⟩,⟨191,-82⟩⟩,⟨25,11⟩⟩,⟨⟨⟨197,-612⟩,⟨-97,-8⟩,⟨-75,-2⟩⟩,⟨-11,44⟩,⟨⟨197,-612⟩,⟨-97,-8⟩,⟨-75,-2⟩⟩,⟨-28,23⟩⟩,⟨⟨⟨899,-326⟩,⟨72,81⟩,⟨-188,-93⟩⟩,⟨7,-12⟩,⟨⟨899,-326⟩,⟨72,81⟩,⟨-188,-93⟩⟩,⟨-9,2⟩⟩,⟨⟨⟨-2706,-1899⟩,⟨111,-273⟩,⟨180,557⟩⟩,⟨-23,52⟩,⟨⟨-2706,-1899⟩,⟨111,-273⟩,⟨180,557⟩⟩,⟨-40,16⟩⟩,⟨⟨⟨-715,144⟩,⟨-77,68⟩,⟨-232,82⟩⟩,⟨5,6⟩,⟨⟨-715,144⟩,⟨-77,68⟩,⟨-232,82⟩⟩,⟨2,-2⟩⟩,⟨⟨⟨10618,-4017⟩,⟨-1228,396⟩,⟨248,2348⟩⟩,⟨-94,-51⟩,⟨⟨10618,-4017⟩,⟨-1228,396⟩,⟨248,2348⟩⟩,⟨-4,-35⟩⟩,⟨⟨⟨106,-35⟩,⟨1,-11⟩,⟨20,-20⟩⟩,⟨6,-5⟩,⟨⟨106,-35⟩,⟨1,-11⟩,⟨20,-20⟩⟩,⟨1,-3⟩⟩,⟨⟨⟨149,-1766⟩,⟨-148,-154⟩,⟨-22,-418⟩⟩,⟨-23,38⟩,⟨⟨149,-1766⟩,⟨-148,-154⟩,⟨-22,-418⟩⟩,⟨2,-6⟩⟩,⟨⟨⟨-1079,-1360⟩,⟨88,206⟩,⟨438,-178⟩⟩,⟨1,0⟩,⟨⟨-1079,-1360⟩,⟨88,206⟩,⟨438,-178⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-260,171⟩,⟨-9,105⟩,⟨-156,35⟩⟩,⟨-45,14⟩,⟨⟨-260,171⟩,⟨-9,105⟩,⟨-156,35⟩⟩,⟨-13,-1⟩⟩,⟨⟨⟨4788,11635⟩,⟨-368,-1392⟩,⟨-2791,279⟩⟩,⟨-48,5⟩,⟨⟨4788,11635⟩,⟨-368,-1392⟩,⟨-2791,279⟩⟩,⟨-9,17⟩⟩,⟨⟨⟨-3060,297⟩,⟨201,45⟩,⟨399,-551⟩⟩,⟨50,-43⟩,⟨⟨-3060,297⟩,⟨201,45⟩,⟨399,-551⟩⟩,⟨-1,-29⟩⟩,⟨⟨⟨600,-1⟩,⟨27,47⟩,⟨-119,-72⟩⟩,⟨-25,-4⟩,⟨⟨600,-1⟩,⟨27,47⟩,⟨-119,-72⟩⟩,⟨-12,3⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre0 : ∀ i, prepared (1 : Cb (⟨2,-1⟩:G) ⟨-1,17⟩) ⟨65,55⟩ ⟨-9963462500,938887500⟩ (picked vs0 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject0 : ∀ i j, Arrives (picked vs0 i).w (picked vs0 j) → i=j := by
  apply injectTags _ (⟨9,28,3⟩ : Place 41) (⟨10,18,82⟩ : Place 101) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc0 : ∀ i : Fin 25, (test left ⟨65,55⟩ ⟨-9963462500,938887500⟩ (picked vs0 i).w && test right ⟨65,55⟩ ⟨-9963462500,938887500⟩ (picked vs0 i).w) = true → i.val ∈ [0] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut0 : Reject ⟨65,55⟩ ⟨-9963462500,938887500⟩ (3*(picked vs0 ⟨0,by decide⟩).t) (picked vs0 ⟨0,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨938887500,9963462500⟩ ⟨187777500,1992692500⟩ ⟨1,0⟩ _ ⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩ 5757
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨2,-1⟩:G)^11*(⟨2,1⟩:G)^5*(⟨5,2⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨2,-1⟩:G)^10*(⟨2,1⟩:G)^4*(⟨5,2⟩:G)^5) (by decide) (by decide) (losses (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (lost5 (p:=⟨2,-1⟩) (q:=⟨2,1⟩) (fromPrime (by decide)) (by decide) (cpCert ⟨-1,0⟩ (by decide)) (otherFive _ _) 10) (cpCert ⟨419,-360⟩ (by decide))) (lost5 (p:=⟨2,1⟩) (q:=⟨2,-1⟩) (fromPrime (by decide)) (by decide) (cpCert ⟨-1,0⟩ (by decide)) (special5 _ _) 4) (cpCert ⟨-10,-6⟩ (by decide))) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,2⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨1636,486⟩ (by decide)))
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
lemma deny0 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨2,-1⟩:G) ⟨-1,17⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (1 : Cb (⟨2,-1⟩:G) ⟨-1,17⟩) ⟨65,55⟩ ⟨-9963462500,938887500⟩ := by
  apply noExit φ S _ _ _ vs0 [0] inject0 pre0 loc0
  intro i hi
  simp at hi
  · obtain rfl : i = ⟨0,by decide⟩ := Fin.ext hi
    exact cut0
end F200
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma done200 (clh : Squarefree ((⟨2,-1⟩:G)*⟨-1,17⟩) → Short ⟨2,-1⟩ ⟨-1,17⟩) : ¬ bad ⟨65,55⟩ := by
  have he : Squarefree (⟨2,-1⟩:G) := (sfPrime (by decide))
  have hf : Squarefree (⟨-1,17⟩:G) := (sfTwo ⟨1,-1⟩ ⟨-9,8⟩ (by decide) (cp (by decide)) (by decide) (sfTwo ⟨2,1⟩ ⟨-2,5⟩ (by decide) (cp (by decide)) (by decide) (sfPrime (by decide))))
  have hp : IsCoprime (⟨2,-1⟩:G) ⟨-1,17⟩ := (cpCert ⟨7,4⟩ (by decide))
  have hh := clh (squarefree_mul_iff.mpr ⟨hp.isRelPrime,he,hf⟩)
  obtain ⟨K,_,_,φ,S⟩ := construct (by decide) he hf hp
    (lower hh (mul_ne_zero he.ne_zero hf.ne_zero))
  apply splitCase (e:=⟨2,-1⟩) (f:=⟨-1,17⟩) _ ⟨2,-1⟩ ⟨2,2⟩ (by decide) (by decide)
    (by unfold multiple;decide)
  · exact F200.deny0 φ S
  · right;left;unfold multiple;decide
namespace F201
def vs0 : List (Rep ⟨1,0⟩ ⟨-3,7⟩) := [⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-11,24⟩,⟨6,6⟩,⟨4,11⟩⟩,⟨6,1⟩,⟨⟨-11,24⟩,⟨6,6⟩,⟨4,11⟩⟩,⟨-2,0⟩⟩,⟨⟨⟨34,-47⟩,⟨-5,15⟩,⟨27,12⟩⟩,⟨-3,2⟩,⟨⟨34,-47⟩,⟨-5,15⟩,⟨27,12⟩⟩,⟨-1,1⟩⟩,⟨⟨⟨119,-54⟩,⟨-26,17⟩,⟨30,64⟩⟩,⟨-5,4⟩,⟨⟨119,-54⟩,⟨-26,17⟩,⟨30,64⟩⟩,⟨-6,-1⟩⟩,⟨⟨⟨-29,-18⟩,⟨-17,-11⟩,⟨36,10⟩⟩,⟨-1,14⟩,⟨⟨-29,-18⟩,⟨-17,-11⟩,⟨36,10⟩⟩,⟨7,-1⟩⟩,⟨⟨⟨-53,68⟩,⟨-22,3⟩,⟨38,-22⟩⟩,⟨1,0⟩,⟨⟨-53,68⟩,⟨-22,3⟩,⟨38,-22⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-828,55⟩,⟨-162,-141⟩,⟨398,135⟩⟩,⟨6,1⟩,⟨⟨-828,55⟩,⟨-162,-141⟩,⟨398,135⟩⟩,⟨2,3⟩⟩,⟨⟨⟨162,25⟩,⟨-18,-27⟩,⟨-4,-37⟩⟩,⟨22,5⟩,⟨⟨162,25⟩,⟨-18,-27⟩,⟨-4,-37⟩⟩,⟨6,12⟩⟩,⟨⟨⟨45,488⟩,⟨7,-55⟩,⟨-247,-105⟩⟩,⟨7,-2⟩,⟨⟨45,488⟩,⟨7,-55⟩,⟨-247,-105⟩⟩,⟨3,2⟩⟩,⟨⟨⟨7,-212⟩,⟨16,54⟩,⟨112,-11⟩⟩,⟨-8,-3⟩,⟨⟨7,-212⟩,⟨16,54⟩,⟨112,-11⟩⟩,⟨1,-1⟩⟩,⟨⟨⟨-59,-12⟩,⟨19,3⟩,⟨-2,-37⟩⟩,⟨-8,5⟩,⟨⟨-59,-12⟩,⟨19,3⟩,⟨-2,-37⟩⟩,⟨3,4⟩⟩,⟨⟨⟨-6,1⟩,⟨-1,1⟩,⟨4,-1⟩⟩,⟨3,-2⟩,⟨⟨-6,1⟩,⟨-1,1⟩,⟨4,-1⟩⟩,⟨3,1⟩⟩,⟨⟨⟨332,-193⟩,⟨-72,70⟩,⟨113,155⟩⟩,⟨8,5⟩,⟨⟨332,-193⟩,⟨-72,70⟩,⟨113,155⟩⟩,⟨-4,-2⟩⟩,⟨⟨⟨8,-1⟩,⟨17,8⟩,⟨-20,-30⟩⟩,⟨6,1⟩,⟨⟨8,-1⟩,⟨17,8⟩,⟨-20,-30⟩⟩,⟨-2,-4⟩⟩,⟨⟨⟨-134,-41⟩,⟨-33,0⟩,⟨-2,10⟩⟩,⟨-10,-9⟩,⟨⟨-134,-41⟩,⟨-33,0⟩,⟨-2,10⟩⟩,⟨-2,-12⟩⟩,⟨⟨⟨52,11⟩,⟨1,-12⟩,⟨-35,26⟩⟩,⟨4,-11⟩,⟨⟨52,11⟩,⟨1,-12⟩,⟨-35,26⟩⟩,⟨9,-3⟩⟩,⟨⟨⟨-15,-60⟩,⟨-16,-2⟩,⟨-23,-22⟩⟩,⟨-6,-1⟩,⟨⟨-15,-60⟩,⟨-16,-2⟩,⟨-23,-22⟩⟩,⟨-2,1⟩⟩,⟨⟨⟨95,62⟩,⟨22,-19⟩,⟨56,-4⟩⟩,⟨-3,2⟩,⟨⟨95,62⟩,⟨22,-19⟩,⟨56,-4⟩⟩,⟨-1,-1⟩⟩,⟨⟨⟨-94,-15⟩,⟨-16,-22⟩,⟨46,23⟩⟩,⟨-1,0⟩,⟨⟨-94,-15⟩,⟨-16,-22⟩,⟨46,23⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-18,107⟩,⟨25,13⟩,⟨23,47⟩⟩,⟨-4,-1⟩,⟨⟨-18,107⟩,⟨25,13⟩,⟨23,47⟩⟩,⟨0,-1⟩⟩,⟨⟨⟨-24,-61⟩,⟨-17,2⟩,⟨-29,-17⟩⟩,⟨0,1⟩,⟨⟨-24,-61⟩,⟨-17,2⟩,⟨-29,-17⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-182,-177⟩,⟨-36,-55⟩,⟨40,48⟩⟩,⟨-8,-3⟩,⟨⟨-182,-177⟩,⟨-36,-55⟩,⟨40,48⟩⟩,⟨-1,4⟩⟩,⟨⟨⟨66,-27⟩,⟨-28,5⟩,⟨-11,30⟩⟩,⟨-2,-3⟩,⟨⟨66,-27⟩,⟨-28,5⟩,⟨-11,30⟩⟩,⟨0,1⟩⟩,⟨⟨⟨56,-73⟩,⟨16,-4⟩,⟨-37,9⟩⟩,⟨-4,1⟩,⟨⟨56,-73⟩,⟨16,-4⟩,⟨-37,9⟩⟩,⟨0,-1⟩⟩,⟨⟨⟨-65,96⟩,⟨-5,31⟩,⟨-5,9⟩⟩,⟨-3,-10⟩,⟨⟨-65,96⟩,⟨-5,31⟩,⟨-5,9⟩⟩,⟨-2,-3⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre0 : ∀ i, prepared (1 : Cb (⟨1,0⟩:G) ⟨-3,7⟩) ⟨71,47⟩ ⟨-9239723204,20381069372⟩ (picked vs0 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject0 : ∀ i j, Arrives (picked vs0 i).w (picked vs0 j) → i=j := by
  apply injectTags _ (⟨9,39,11⟩ : Place 41) (⟨10,85,40⟩ : Place 101) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc0 : ∀ i : Fin 25, (test left ⟨71,47⟩ ⟨-9239723204,20381069372⟩ (picked vs0 i).w && test right ⟨71,47⟩ ⟨-9239723204,20381069372⟩ (picked vs0 i).w) = true → i.val ∈ [] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny0 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨1,0⟩:G) ⟨-3,7⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (1 : Cb (⟨1,0⟩:G) ⟨-3,7⟩) ⟨71,47⟩ ⟨-9239723204,20381069372⟩ := by
  apply noExit φ S _ _ _ vs0 [] inject0 pre0 loc0
  intro i hi
  simp at hi
end F201
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma done201 (clh : Squarefree ((⟨1,0⟩:G)*⟨-3,7⟩) → Short ⟨1,0⟩ ⟨-3,7⟩) : ¬ bad ⟨71,47⟩ := by
  have he : Squarefree (⟨1,0⟩:G) := (by exact IsUnit.squarefree (Zsqrtd.norm_eq_one_iff.mp (by decide)))
  have hf : Squarefree (⟨-3,7⟩:G) := (sfTwo ⟨1,-1⟩ ⟨-5,2⟩ (by decide) (cp (by decide)) (by decide) (sfPrime (by decide)))
  have hp : IsCoprime (⟨1,0⟩:G) ⟨-3,7⟩ := (cp (by decide))
  have hh := clh (squarefree_mul_iff.mpr ⟨hp.isRelPrime,he,hf⟩)
  obtain ⟨K,_,_,φ,S⟩ := construct (by decide) he hf hp
    (lower hh (mul_ne_zero he.ne_zero hf.ne_zero))
  apply splitCase (e:=⟨1,0⟩) (f:=⟨-3,7⟩) _ ⟨3,-4⟩ ⟨2,1⟩ (by decide) (by decide)
    (by unfold multiple;decide)
  · exact F201.deny0 φ S
  · right;left;unfold multiple;decide
namespace F202
def vs0 : List (Rep ⟨1,0⟩ ⟨3,-7⟩) := [⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨53,-68⟩,⟨22,-3⟩,⟨38,-22⟩⟩,⟨-1,0⟩,⟨⟨53,-68⟩,⟨22,-3⟩,⟨38,-22⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-59,-12⟩,⟨19,3⟩,⟨2,37⟩⟩,⟨-8,5⟩,⟨⟨-59,-12⟩,⟨19,3⟩,⟨2,37⟩⟩,⟨3,4⟩⟩,⟨⟨⟨-52,-11⟩,⟨-1,12⟩,⟨-35,26⟩⟩,⟨-4,11⟩,⟨⟨-52,-11⟩,⟨-1,12⟩,⟨-35,26⟩⟩,⟨-6,4⟩⟩,⟨⟨⟨-24,-61⟩,⟨-17,2⟩,⟨29,17⟩⟩,⟨0,1⟩,⟨⟨-24,-61⟩,⟨-17,2⟩,⟨29,17⟩⟩,⟨0,0⟩⟩,⟨⟨⟨18,-29⟩,⟨11,-17⟩,⟨10,-36⟩⟩,⟨14,1⟩,⟨⟨18,-29⟩,⟨11,-17⟩,⟨10,-36⟩⟩,⟨7,2⟩⟩,⟨⟨⟨7,-212⟩,⟨16,54⟩,⟨-112,11⟩⟩,⟨-8,-3⟩,⟨⟨7,-212⟩,⟨16,54⟩,⟨-112,11⟩⟩,⟨1,-1⟩⟩,⟨⟨⟨134,41⟩,⟨33,0⟩,⟨-2,10⟩⟩,⟨10,9⟩,⟨⟨134,41⟩,⟨33,0⟩,⟨-2,10⟩⟩,⟨-1,7⟩⟩,⟨⟨⟨-18,107⟩,⟨25,13⟩,⟨-23,-47⟩⟩,⟨-4,-1⟩,⟨⟨-18,107⟩,⟨25,13⟩,⟨-23,-47⟩⟩,⟨0,-1⟩⟩,⟨⟨⟨-163,72⟩,⟨13,-29⟩,⟨76,66⟩⟩,⟨13,-12⟩,⟨⟨-163,72⟩,⟨13,-29⟩,⟨76,66⟩⟩,⟨6,-1⟩⟩,⟨⟨⟨-54,-119⟩,⟨17,26⟩,⟨-64,30⟩⟩,⟨-4,-5⟩,⟨⟨-54,-119⟩,⟨17,26⟩,⟨-64,30⟩⟩,⟨1,5⟩⟩,⟨⟨⟨-25,-10⟩,⟨16,14⟩,⟨-30,-4⟩⟩,⟨-1,6⟩,⟨⟨-25,-10⟩,⟨16,14⟩,⟨-30,-4⟩⟩,⟨3,-1⟩⟩,⟨⟨⟨8,-1⟩,⟨17,8⟩,⟨20,30⟩⟩,⟨6,1⟩,⟨⟨8,-1⟩,⟨17,8⟩,⟨20,30⟩⟩,⟨-2,-4⟩⟩,⟨⟨⟨94,15⟩,⟨16,22⟩,⟨46,23⟩⟩,⟨1,0⟩,⟨⟨94,15⟩,⟨16,22⟩,⟨46,23⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-73,-56⟩,⟨-4,-16⟩,⟨-9,-37⟩⟩,⟨-1,-4⟩,⟨⟨-73,-56⟩,⟨-4,-16⟩,⟨-9,-37⟩⟩,⟨0,1⟩⟩,⟨⟨⟨47,34⟩,⟨-15,-5⟩,⟨12,-27⟩⟩,⟨2,3⟩,⟨⟨47,34⟩,⟨-15,-5⟩,⟨12,-27⟩⟩,⟨1,-1⟩⟩,⟨⟨⟨-25,162⟩,⟨27,-18⟩,⟨-37,4⟩⟩,⟨5,-22⟩,⟨⟨-25,162⟩,⟨27,-18⟩,⟨-37,4⟩⟩,⟨16,-7⟩⟩,⟨⟨⟨193,332⟩,⟨-70,-72⟩,⟨155,-113⟩⟩,⟨5,-8⟩,⟨⟨193,332⟩,⟨-70,-72⟩,⟨155,-113⟩⟩,⟨4,2⟩⟩,⟨⟨⟨-62,95⟩,⟨19,22⟩,⟨-4,-56⟩⟩,⟨2,3⟩,⟨⟨-62,95⟩,⟨19,22⟩,⟨-4,-56⟩⟩,⟨-1,-2⟩⟩,⟨⟨⟨27,66⟩,⟨-5,-28⟩,⟨30,11⟩⟩,⟨-3,2⟩,⟨⟨27,66⟩,⟨-5,-28⟩,⟨30,11⟩⟩,⟨0,-1⟩⟩,⟨⟨⟨24,11⟩,⟨6,-6⟩,⟨-11,4⟩⟩,⟨-1,6⟩,⟨⟨24,11⟩,⟨6,-6⟩,⟨-11,4⟩⟩,⟨2,0⟩⟩,⟨⟨⟨-174,-163⟩,⟨-52,31⟩,⟨122,15⟩⟩,⟨-2,-3⟩,⟨⟨-174,-163⟩,⟨-52,31⟩,⟨122,15⟩⟩,⟨-2,1⟩⟩,⟨⟨⟨-6,1⟩,⟨-1,1⟩,⟨-4,1⟩⟩,⟨3,-2⟩,⟨⟨-6,1⟩,⟨-1,1⟩,⟨-4,1⟩⟩,⟨3,1⟩⟩,⟨⟨⟨-15,-60⟩,⟨-16,-2⟩,⟨23,22⟩⟩,⟨-6,-1⟩,⟨⟨-15,-60⟩,⟨-16,-2⟩,⟨23,22⟩⟩,⟨-2,1⟩⟩,⟨⟨⟨177,-182⟩,⟨55,-36⟩,⟨48,-40⟩⟩,⟨-3,8⟩,⟨⟨177,-182⟩,⟨55,-36⟩,⟨48,-40⟩⟩,⟨-2,4⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre0 : ∀ i, prepared (1 : Cb (⟨1,0⟩:G) ⟨3,-7⟩) ⟨83,19⟩ ⟨-10367081972,19831391404⟩ (picked vs0 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject0 : ∀ i j, Arrives (picked vs0 i).w (picked vs0 j) → i=j := by
  apply injectTags _ (⟨9,39,30⟩ : Place 41) (⟨10,85,61⟩ : Place 101) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc0 : ∀ i : Fin 25, (test left ⟨83,19⟩ ⟨-10367081972,19831391404⟩ (picked vs0 i).w && test right ⟨83,19⟩ ⟨-10367081972,19831391404⟩ (picked vs0 i).w) = true → i.val ∈ [] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny0 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨1,0⟩:G) ⟨3,-7⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (1 : Cb (⟨1,0⟩:G) ⟨3,-7⟩) ⟨83,19⟩ ⟨-10367081972,19831391404⟩ := by
  apply noExit φ S _ _ _ vs0 [] inject0 pre0 loc0
  intro i hi
  simp at hi
end F202
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma done202 (clh : Squarefree ((⟨1,0⟩:G)*⟨3,-7⟩) → Short ⟨1,0⟩ ⟨3,-7⟩) : ¬ bad ⟨83,19⟩ := by
  have he : Squarefree (⟨1,0⟩:G) := (by exact IsUnit.squarefree (Zsqrtd.norm_eq_one_iff.mp (by decide)))
  have hf : Squarefree (⟨3,-7⟩:G) := (sfTwo ⟨1,-1⟩ ⟨5,-2⟩ (by decide) (cp (by decide)) (by decide) (sfPrime (by decide)))
  have hp : IsCoprime (⟨1,0⟩:G) ⟨3,-7⟩ := (cp (by decide))
  have hh := clh (squarefree_mul_iff.mpr ⟨hp.isRelPrime,he,hf⟩)
  obtain ⟨K,_,_,φ,S⟩ := construct (by decide) he hf hp
    (lower hh (mul_ne_zero he.ne_zero hf.ne_zero))
  apply splitCase (e:=⟨1,0⟩) (f:=⟨3,-7⟩) _ ⟨3,4⟩ ⟨2,2⟩ (by decide) (by decide)
    (by unfold multiple;decide)
  · exact F202.deny0 φ S
  · right;left;unfold multiple;decide
namespace F203
def vs0 : List (Rep ⟨2,1⟩ ⟨11,-13⟩) := [⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨350,353⟩,⟨83,12⟩,⟨-223,57⟩⟩,⟨60,13⟩,⟨⟨350,353⟩,⟨83,12⟩,⟨-223,57⟩⟩,⟨-10,-14⟩⟩,⟨⟨⟨1314,-641⟩,⟨-96,-149⟩,⟨20,287⟩⟩,⟨-38,33⟩,⟨⟨1314,-641⟩,⟨-96,-149⟩,⟨20,287⟩⟩,⟨-33,-8⟩⟩,⟨⟨⟨281,-120⟩,⟨-27,-30⟩,⟨10,59⟩⟩,⟨1,0⟩,⟨⟨281,-120⟩,⟨-27,-30⟩,⟨10,59⟩⟩,⟨0,0⟩⟩,⟨⟨⟨2448,3503⟩,⟨-462,-180⟩,⟨388,-851⟩⟩,⟨-9,-46⟩,⟨⟨2448,3503⟩,⟨-462,-180⟩,⟨388,-851⟩⟩,⟨3,0⟩⟩,⟨⟨⟨-131,310⟩,⟨-17,41⟩,⟨20,47⟩⟩,⟨-26,15⟩,⟨⟨-131,310⟩,⟨-17,41⟩,⟨20,47⟩⟩,⟨-13,11⟩⟩,⟨⟨⟨9319,-8376⟩,⟨41,328⟩,⟨-561,-2400⟩⟩,⟨167,-172⟩,⟨⟨9319,-8376⟩,⟨41,328⟩,⟨-561,-2400⟩⟩,⟨123,30⟩⟩,⟨⟨⟨5928,-3965⟩,⟨593,190⟩,⟨616,-676⟩⟩,⟨2,105⟩,⟨⟨5928,-3965⟩,⟨593,190⟩,⟨616,-676⟩⟩,⟨-24,43⟩⟩,⟨⟨⟨-120,-281⟩,⟨-18,-6⟩,⟨26,-22⟩⟩,⟨0,1⟩,⟨⟨-120,-281⟩,⟨-18,-6⟩,⟨26,-22⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-1274,49575⟩,⟨-3092,4590⟩,⟨-297,9641⟩⟩,⟨246,5⟩,⟨⟨-1274,49575⟩,⟨-3092,4590⟩,⟨-297,9641⟩⟩,⟨-36,88⟩⟩,⟨⟨⟨-4895,2582⟩,⟨-358,-1163⟩,⟨784,-1008⟩⟩,⟨-155,-28⟩,⟨⟨-4895,2582⟩,⟨-358,-1163⟩,⟨784,-1008⟩⟩,⟨53,116⟩⟩,⟨⟨⟨60,139⟩,⟨-15,-9⟩,⟨20,-28⟩⟩,⟨0,1⟩,⟨⟨60,139⟩,⟨-15,-9⟩,⟨20,-28⟩⟩,⟨0,0⟩⟩,⟨⟨⟨504,-3271⟩,⟨213,-311⟩,⟨118,-740⟩⟩,⟨-28,23⟩,⟨⟨504,-3271⟩,⟨213,-311⟩,⟨118,-740⟩⟩,⟨-9,17⟩⟩,⟨⟨⟨1485,-1754⟩,⟨240,-114⟩,⟨330,-405⟩⟩,⟨0,-1⟩,⟨⟨1485,-1754⟩,⟨240,-114⟩,⟨330,-405⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-545,-272⟩,⟨-37,70⟩,⟨131,-95⟩⟩,⟨5,18⟩,⟨⟨-545,-272⟩,⟨-37,70⟩,⟨131,-95⟩⟩,⟨-2,8⟩⟩,⟨⟨⟨-8688,-4373⟩,⟨-691,-881⟩,⟨-1979,-954⟩⟩,⟨-31,-44⟩,⟨⟨-8688,-4373⟩,⟨-691,-881⟩,⟨-1979,-954⟩⟩,⟨-4,35⟩⟩,⟨⟨⟨606,-769⟩,⟨-85,89⟩,⟨-46,-61⟩⟩,⟨-17,42⟩,⟨⟨606,-769⟩,⟨-85,89⟩,⟨-46,-61⟩⟩,⟨-6,-14⟩⟩,⟨⟨⟨4770,5041⟩,⟨525,-606⟩,⟨-1527,396⟩⟩,⟨0,-1⟩,⟨⟨4770,5041⟩,⟨525,-606⟩,⟨-1527,396⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-1054,-1165⟩,⟨-102,-466⟩,⟨-696,-379⟩⟩,⟨-109,-60⟩,⟨⟨-1054,-1165⟩,⟨-102,-466⟩,⟨-696,-379⟩⟩,⟨-22,-6⟩⟩,⟨⟨⟨0,1⟩,⟨1,-1⟩,⟨-2,-2⟩⟩,⟨0,-1⟩,⟨⟨0,1⟩,⟨1,-1⟩,⟨-2,-2⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-1605,1362⟩,⟨56,-230⟩,⟨462,142⟩⟩,⟨-25,-18⟩,⟨⟨-1605,1362⟩,⟨56,-230⟩,⟨462,142⟩⟩,⟨-4,-2⟩⟩,⟨⟨⟨-8517,-13462⟩,⟨-1409,1161⟩,⟨3467,-211⟩⟩,⟨101,-16⟩,⟨⟨-8517,-13462⟩,⟨-1409,1161⟩,⟨3467,-211⟩⟩,⟨-47,15⟩⟩,⟨⟨⟨-1979,666⟩,⟨102,-210⟩,⟨365,259⟩⟩,⟨53,-18⟩,⟨⟨-1979,666⟩,⟨102,-210⟩,⟨365,259⟩⟩,⟨-15,4⟩⟩,⟨⟨⟨9957,930⟩,⟨-626,138⟩,⟨-792,-1282⟩⟩,⟨73,190⟩,⟨⟨9957,930⟩,⟨-626,138⟩,⟨-792,-1282⟩⟩,⟨50,-8⟩⟩,⟨⟨⟨64,345⟩,⟨-45,-45⟩,⟨53,-98⟩⟩,⟨-1,0⟩,⟨⟨64,345⟩,⟨-45,-45⟩,⟨53,-98⟩⟩,⟨0,0⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre0 : ∀ i, prepared (1 : Cb (⟨2,1⟩:G) ⟨11,-13⟩) ⟨85,5⟩ ⟨7271587500,6875762500⟩ (picked vs0 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject0 : ∀ i j, Arrives (picked vs0 i).w (picked vs0 j) → i=j := by
  apply injectTags _ (⟨9,30,24⟩ : Place 41) (⟨91,3,28⟩ : Place 101) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc0 : ∀ i : Fin 25, (test left ⟨85,5⟩ ⟨7271587500,6875762500⟩ (picked vs0 i).w && test right ⟨85,5⟩ ⟨7271587500,6875762500⟩ (picked vs0 i).w) = true → i.val ∈ [0] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut0 : Reject ⟨85,5⟩ ⟨7271587500,6875762500⟩ (3*(picked vs0 ⟨0,by decide⟩).t) (picked vs0 ⟨0,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨7271587500,6875762500⟩ ⟨1454317500,1375152500⟩ ⟨1,0⟩ _ ⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩ 5757
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨2,-1⟩:G)^5*(⟨2,1⟩:G)^11*(⟨5,2⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨2,-1⟩:G)^4*(⟨2,1⟩:G)^10*(⟨5,2⟩:G)^5) (by decide) (by decide) (losses (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (lost5 (p:=⟨2,-1⟩) (q:=⟨2,1⟩) (fromPrime (by decide)) (by decide) (cpCert ⟨-1,0⟩ (by decide)) (otherFive _ _) 4) (cpCert ⟨2,-4⟩ (by decide))) (lost5 (p:=⟨2,1⟩) (q:=⟨2,-1⟩) (fromPrime (by decide)) (by decide) (cpCert ⟨-1,0⟩ (by decide)) (special5 _ _) 10) (cpCert ⟨-121,-1319⟩ (by decide))) (loses (oddOk (p:=29) (n:=7) (j:=100049282592) (m:=(⟨5,2⟩:G)^5) (by decide) (by decide) (by decide) ⟨5,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-1716,-1577⟩ (by decide)))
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
lemma deny0 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨2,1⟩:G) ⟨11,-13⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (1 : Cb (⟨2,1⟩:G) ⟨11,-13⟩) ⟨85,5⟩ ⟨7271587500,6875762500⟩ := by
  apply noExit φ S _ _ _ vs0 [0] inject0 pre0 loc0
  intro i hi
  simp at hi
  · obtain rfl : i = ⟨0,by decide⟩ := Fin.ext hi
    exact cut0
end F203
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma done203 (clh : Squarefree ((⟨2,1⟩:G)*⟨11,-13⟩) → Short ⟨2,1⟩ ⟨11,-13⟩) : ¬ bad ⟨85,5⟩ := by
  have he : Squarefree (⟨2,1⟩:G) := (sfPrime (by decide))
  have hf : Squarefree (⟨11,-13⟩:G) := (sfTwo ⟨1,-1⟩ ⟨12,-1⟩ (by decide) (cp (by decide)) (by decide) (sfTwo ⟨2,-1⟩ ⟨5,2⟩ (by decide) (cp (by decide)) (by decide) (sfPrime (by decide))))
  have hp : IsCoprime (⟨2,1⟩:G) ⟨11,-13⟩ := (cpCert ⟨-7,-2⟩ (by decide))
  have hh := clh (squarefree_mul_iff.mpr ⟨hp.isRelPrime,he,hf⟩)
  obtain ⟨K,_,_,φ,S⟩ := construct (by decide) he hf hp
    (lower hh (mul_ne_zero he.ne_zero hf.ne_zero))
  apply splitCase (e:=⟨2,1⟩) (f:=⟨11,-13⟩) _ ⟨2,1⟩ ⟨1,1⟩ (by decide) (by decide)
    (by unfold multiple;decide)
  · exact F203.deny0 φ S
  · right;left;unfold multiple;decide
namespace F204
def vs0 : List (Rep ⟨1,0⟩ ⟨73,45⟩) := [⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-5384,-6315⟩,⟨-330,-204⟩,⟨-1436,-1124⟩⟩,⟨-104,-29⟩,⟨⟨-5384,-6315⟩,⟨-330,-204⟩,⟨-1436,-1124⟩⟩,⟨40,61⟩⟩,⟨⟨⟨-2021,2982⟩,⟨195,-40⟩,⟨-372,-687⟩⟩,⟨-31,50⟩,⟨⟨-2021,2982⟩,⟨195,-40⟩,⟨-372,-687⟩⟩,⟨-22,18⟩⟩,⟨⟨⟨899,-248⟩,⟨73,14⟩,⟨61,85⟩⟩,⟨35,-44⟩,⟨⟨899,-248⟩,⟨73,14⟩,⟨61,85⟩⟩,⟨-1,7⟩⟩,⟨⟨⟨-14818,35179⟩,⟨-1507,-624⟩,⟨8369,-2895⟩⟩,⟨-336,179⟩,⟨⟨-14818,35179⟩,⟨-1507,-624⟩,⟨8369,-2895⟩⟩,⟨-151,-110⟩⟩,⟨⟨⟨-406,-1193⟩,⟨23,97⟩,⟨118,-171⟩⟩,⟨-53,-22⟩,⟨⟨-406,-1193⟩,⟨23,97⟩,⟨118,-171⟩⟩,⟨-21,0⟩⟩,⟨⟨⟨-5371,-4012⟩,⟨186,287⟩,⟨852,-607⟩⟩,⟨107,-78⟩,⟨⟨-5371,-4012⟩,⟨186,287⟩,⟨852,-607⟩⟩,⟨-99,-19⟩⟩,⟨⟨⟨-1057,430⟩,⟨84,146⟩,⟨533,-266⟩⟩,⟨-112,-53⟩,⟨⟨-1057,430⟩,⟨84,146⟩,⟨533,-266⟩⟩,⟨-48,34⟩⟩,⟨⟨⟨-1703,-164⟩,⟨41,61⟩,⟨99,-280⟩⟩,⟨0,-19⟩,⟨⟨-1703,-164⟩,⟨41,61⟩,⟨99,-280⟩⟩,⟨-6,0⟩⟩,⟨⟨⟨555,-9882⟩,⟨-421,-78⟩,⟨-2182,-2273⟩⟩,⟨-85,232⟩,⟨⟨555,-9882⟩,⟨-421,-78⟩,⟨-2182,-2273⟩⟩,⟨-87,-88⟩⟩,⟨⟨⟨554,1339⟩,⟨-72,15⟩,⟨155,-294⟩⟩,⟨-22,7⟩,⟨⟨554,1339⟩,⟨-72,15⟩,⟨155,-294⟩⟩,⟨16,12⟩⟩,⟨⟨⟨-966,275⟩,⟨-10,-54⟩,⟨209,142⟩⟩,⟨-11,-24⟩,⟨⟨-966,275⟩,⟨-10,-54⟩,⟨209,142⟩⟩,⟨-6,21⟩⟩,⟨⟨⟨-469,-42⟩,⟨-24,-10⟩,⟨-168,-32⟩⟩,⟨23,18⟩,⟨⟨-469,-42⟩,⟨-24,-10⟩,⟨-168,-32⟩⟩,⟨5,24⟩⟩,⟨⟨⟨-2432,-3489⟩,⟨-316,149⟩,⟨-22,-297⟩⟩,⟨-50,197⟩,⟨⟨-2432,-3489⟩,⟨-316,149⟩,⟨-22,-297⟩⟩,⟨-22,-58⟩⟩,⟨⟨⟨-184,65⟩,⟨-8,7⟩,⟨-38,21⟩⟩,⟨10,3⟩,⟨⟨-184,65⟩,⟨-8,7⟩,⟨-38,21⟩⟩,⟨-1,-4⟩⟩,⟨⟨⟨1249,-6210⟩,⟨-248,222⟩,⟨1230,627⟩⟩,⟨-76,-9⟩,⟨⟨1249,-6210⟩,⟨-248,222⟩,⟨1230,627⟩⟩,⟨18,8⟩⟩,⟨⟨⟨-2312,1041⟩,⟨117,31⟩,⟨-81,-548⟩⟩,⟨-1,-16⟩,⟨⟨-2312,1041⟩,⟨117,31⟩,⟨-81,-548⟩⟩,⟨-7,5⟩⟩,⟨⟨⟨-2152,-531⟩,⟨39,-99⟩,⟨249,430⟩⟩,⟨-5,-32⟩,⟨⟨-2152,-531⟩,⟨39,-99⟩,⟨249,430⟩⟩,⟨-3,-11⟩⟩,⟨⟨⟨-391,-30⟩,⟨-31,-19⟩,⟨-42,-9⟩⟩,⟨-40,29⟩,⟨⟨-391,-30⟩,⟨-31,-19⟩,⟨-42,-9⟩⟩,⟨-23,22⟩⟩,⟨⟨⟨-31336,12137⟩,⟨1520,579⟩,⟨495,-7814⟩⟩,⟨-200,-39⟩,⟨⟨-31336,12137⟩,⟨1520,579⟩,⟨495,-7814⟩⟩,⟨90,48⟩⟩,⟨⟨⟨16853,21600⟩,⟨-990,285⟩,⟨-229,-4546⟩⟩,⟨-139,164⟩,⟨⟨16853,21600⟩,⟨-990,285⟩,⟨-229,-4546⟩⟩,⟨83,-87⟩⟩,⟨⟨⟨-20793,-27684⟩,⟨-370,2032⟩,⟨9008,-3311⟩⟩,⟨-46,-235⟩,⟨⟨-20793,-27684⟩,⟨-370,2032⟩,⟨9008,-3311⟩⟩,⟨116,24⟩⟩,⟨⟨⟨-123,-872⟩,⟨-2,-60⟩,⟨64,-110⟩⟩,⟨-47,20⟩,⟨⟨-123,-872⟩,⟨-2,-60⟩,⟨64,-110⟩⟩,⟨-22,8⟩⟩,⟨⟨⟨3073,1402⟩,⟨-186,105⟩,⟨148,-490⟩⟩,⟨29,0⟩,⟨⟨3073,1402⟩,⟨-186,105⟩,⟨148,-490⟩⟩,⟨-5,4⟩⟩,⟨⟨⟨11454,-9053⟩,⟨481,-146⟩,⟨3719,894⟩⟩,⟨276,-245⟩,⟨⟨11454,-9053⟩,⟨481,-146⟩,⟨3719,894⟩⟩,⟨8,115⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre0 : ∀ i, prepared (1 : Cb (⟨1,0⟩:G) ⟨73,45⟩) ⟨73,45⟩ ⟨-4307794532,1718081100⟩ (picked vs0 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject0 : ∀ i j, Arrives (picked vs0 i).w (picked vs0 j) → i=j := by
  apply injectTags _ (⟨10,20,11⟩ : Place 101) (⟨64,158,188⟩ : Place 241) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc0 : ∀ i : Fin 25, (test left ⟨73,45⟩ ⟨-4307794532,1718081100⟩ (picked vs0 i).w && test right ⟨73,45⟩ ⟨-4307794532,1718081100⟩ (picked vs0 i).w) = true → i.val ∈ [16] := by decide +kernel
def vs1 : List (Rep ⟨1,0⟩ ⟨73,45⟩) := [⟨⟨⟨5806,39259⟩,⟨-1842,15⟩,⟨5621,-5683⟩⟩,⟨-108,255⟩,⟨⟨1,1⟩,⟨1,1⟩,⟨0,0⟩⟩,⟨-66,-47⟩⟩,⟨⟨⟨-3449,-2390⟩,⟨-210,-51⟩,⟨-868,-391⟩⟩,⟨-9,-6⟩,⟨⟨1,1⟩,⟨1,1⟩,⟨0,0⟩⟩,⟨3,4⟩⟩,⟨⟨⟨-2729,-9878⟩,⟨-424,-320⟩,⟨-939,-1391⟩⟩,⟨-105,78⟩,⟨⟨1,1⟩,⟨0,-1⟩,⟨0,0⟩⟩,⟨-68,15⟩⟩,⟨⟨⟨20358,-9675⟩,⟨838,-706⟩,⟨4766,-1058⟩⟩,⟨246,-225⟩,⟨⟨0,0⟩,⟨1,-1⟩,⟨0,0⟩⟩,⟨216,5⟩⟩,⟨⟨⟨261621,-785432⟩,⟨-1916,-42563⟩,⟨25697,-186545⟩⟩,⟨3,402⟩,⟨⟨0,1⟩,⟨1,-1⟩,⟨0,0⟩⟩,⟨22,-45⟩⟩,⟨⟨⟨-46726,-120965⟩,⟨-7049,4026⟩,⟨7551,10130⟩⟩,⟨738,-123⟩,⟨⟨-1,1⟩,⟨0,1⟩,⟨0,0⟩⟩,⟨198,73⟩⟩,⟨⟨⟨-22986,-7457⟩,⟨-1247,69⟩,⟨-5443,-703⟩⟩,⟨-60,-9⟩,⟨⟨0,1⟩,⟨1,1⟩,⟨0,0⟩⟩,⟨-18,-31⟩⟩,⟨⟨⟨-19023,49206⟩,⟨2151,-1192⟩,⟨-8136,-8264⟩⟩,⟨93,192⟩,⟨⟨0,0⟩,⟨0,-1⟩,⟨0,0⟩⟩,⟨53,78⟩⟩,⟨⟨⟨-160610,97393⟩,⟨7326,2046⟩,⟨-12577,-32593⟩⟩,⟨630,-33⟩,⟨⟨1,1⟩,⟨1,1⟩,⟨0,0⟩⟩,⟨36,178⟩⟩,⟨⟨⟨12361,-144540⟩,⟨-1228,-7067⟩,⟨-2448,-28666⟩⟩,⟨405,222⟩,⟨⟨1,0⟩,⟨0,1⟩,⟨0,0⟩⟩,⟨51,163⟩⟩,⟨⟨⟨-16397,-8658⟩,⟨-377,202⟩,⟨-4604,1475⟩⟩,⟨-57,-228⟩,⟨⟨1,0⟩,⟨-1,1⟩,⟨0,0⟩⟩,⟨-34,57⟩⟩,⟨⟨⟨-4764,-859⟩,⟨118,-51⟩,⟨-367,-1649⟩⟩,⟨144,51⟩,⟨⟨0,-1⟩,⟨1,-1⟩,⟨0,0⟩⟩,⟨18,40⟩⟩,⟨⟨⟨12292,38823⟩,⟨249,-3316⟩,⟨-8068,6508⟩⟩,⟨-324,291⟩,⟨⟨1,0⟩,⟨1,-1⟩,⟨0,0⟩⟩,⟨-288,28⟩⟩,⟨⟨⟨51995,-83946⟩,⟨951,-5374⟩,⟨6865,-22541⟩⟩,⟨21,396⟩,⟨⟨-1,0⟩,⟨-1,-1⟩,⟨0,0⟩⟩,⟨-96,-124⟩⟩,⟨⟨⟨8393,2328⟩,⟨-125,384⟩,⟨-1089,-1743⟩⟩,⟨87,30⟩,⟨⟨-1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨10,72⟩⟩,⟨⟨⟨2117,-3830⟩,⟨401,39⟩,⟨-2020,449⟩⟩,⟨-42,3⟩,⟨⟨-1,1⟩,⟨1,1⟩,⟨0,0⟩⟩,⟨2,15⟩⟩,⟨⟨⟨3977,-12946⟩,⟨579,1713⟩,⟨-1523,-4889⟩⟩,⟨27,240⟩,⟨⟨-1,-1⟩,⟨-1,-1⟩,⟨0,0⟩⟩,⟨-21,-53⟩⟩,⟨⟨⟨42119,-176244⟩,⟨45,8559⟩,⟨65218,5787⟩⟩,⟨-204,-651⟩,⟨⟨-1,0⟩,⟨-1,0⟩,⟨0,0⟩⟩,⟨-329,159⟩⟩,⟨⟨⟨-10895,1314⟩,⟨-794,11⟩,⟨-4067,1003⟩⟩,⟨111,-24⟩,⟨⟨1,0⟩,⟨-1,-1⟩,⟨0,0⟩⟩,⟨23,18⟩⟩,⟨⟨⟨152345,-50532⟩,⟨-7699,-3118⟩,⟨-859,37384⟩⟩,⟨-303,-42⟩,⟨⟨-1,0⟩,⟨1,-1⟩,⟨0,0⟩⟩,⟨128,27⟩⟩,⟨⟨⟨-233932,24219⟩,⟨-11594,6139⟩,⟨-50715,19925⟩⟩,⟨-570,-189⟩,⟨⟨-1,0⟩,⟨0,1⟩,⟨0,0⟩⟩,⟨-159,-178⟩⟩,⟨⟨⟨-13937,-4626⟩,⟨471,-626⟩,⟨734,2066⟩⟩,⟨-237,-72⟩,⟨⟨1,0⟩,⟨1,1⟩,⟨0,0⟩⟩,⟨-114,-1⟩⟩,⟨⟨⟨-895,6876⟩,⟨-116,22⟩,⟨1122,365⟩⟩,⟨114,-81⟩,⟨⟨-1,0⟩,⟨0,1⟩,⟨0,0⟩⟩,⟨63,-52⟩⟩,⟨⟨⟨-11799,22618⟩,⟨-93,1380⟩,⟨-1245,5546⟩⟩,⟨75,-114⟩,⟨⟨0,1⟩,⟨0,1⟩,⟨0,0⟩⟩,⟨53,-12⟩⟩,⟨⟨⟨35286,-15105⟩,⟨870,739⟩,⟨-9852,923⟩⟩,⟨-318,-237⟩,⟨⟨0,0⟩,⟨0,1⟩,⟨0,0⟩⟩,⟨-19,-342⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre1 : ∀ i, prepared (obj ⟨1,0⟩ ⟨73,45⟩ ⟨1,0⟩ ⟨-4307794532,1718081100⟩) ⟨73,45⟩ ⟨-4307794532,1718081100⟩ (picked vs1 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject1 : ∀ i j, Arrives (picked vs1 i).w (picked vs1 j) → i=j := by
  apply injectTags _ (⟨10,20,11⟩ : Place 101) (⟨64,158,188⟩ : Place 241) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc1 : ∀ i : Fin 25, (test left ⟨73,45⟩ ⟨-4307794532,1718081100⟩ (picked vs1 i).w && test right ⟨73,45⟩ ⟨-4307794532,1718081100⟩ (picked vs1 i).w) = true → i.val ∈ [17] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut16 : Reject ⟨73,45⟩ ⟨-4307794532,1718081100⟩ (3*(picked vs0 ⟨16,by decide⟩).t) (picked vs0 ⟨16,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨1718081100,4307794532⟩ ⟨1718081100,4307794532⟩ ⟨1,0⟩ _ ⟨⟨-1009775549,2172438410⟩,⟨2202202051,-675619920⟩,⟨-1035899173,-38911978⟩⟩ 98008
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨59,-14⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨59,-14⟩:G)^5) (by decide) (by decide) (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=3677) (n:=7) (j:=6683116543232829597725046816) (m:=(⟨59,-14⟩:G)^5) (by decide) (by decide) (by decide) ⟨59,-14⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-241998648,-215547124⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨893,718⟩,⟨1144,307⟩,⟨-171,47⟩⟩ ⟨⟨-1570,753⟩,⟨-4,-1179⟩,⟨-756,-38⟩⟩ ⟨⟨397,509⟩,⟨-254,721⟩,⟨1595,238⟩⟩ ⟨251,-3⟩ ⟨-1347,-520⟩ ⟨103,789⟩ (by decide +kernel))
  case hb => exact cpCert ⟨569378025,520179880⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut42 : Reject ⟨73,45⟩ ⟨-4307794532,1718081100⟩ (3*(picked vs1 ⟨17,by decide⟩).t) (picked vs1 ⟨17,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨1718081100,4307794532⟩ ⟨1718081100,4307794532⟩ ⟨1,0⟩ _ ⟨⟨-2030107876,-546421469⟩,⟨-148386760,-1585585693⟩,⟨-156322470,487128551⟩⟩ 910932
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨59,-14⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨59,-14⟩:G)^5) (by decide) (by decide) (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=3677) (n:=7) (j:=6683116543232829597725046816) (m:=(⟨59,-14⟩:G)^5) (by decide) (by decide) (by decide) ⟨59,-14⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-241998648,-215547124⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨-338,-157⟩,⟨1254,-478⟩,⟨1066,15⟩⟩ ⟨⟨725,270⟩,⟨1337,734⟩,⟨350,-376⟩⟩ ⟨⟨504,-871⟩,⟨-524,617⟩,⟨996,-1034⟩⟩ ⟨-221,32⟩ ⟨-608,-189⟩ ⟨569,249⟩ (by decide +kernel))
  case hb => exact cpCert ⟨1380309681,136574016⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny0 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨1,0⟩:G) ⟨73,45⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (1 : Cb (⟨1,0⟩:G) ⟨73,45⟩) ⟨73,45⟩ ⟨-4307794532,1718081100⟩ := by
  apply noExit φ S _ _ _ vs0 [16] inject0 pre0 loc0
  intro i hi
  simp at hi
  · obtain rfl : i = ⟨16,by decide⟩ := Fin.ext hi
    exact cut16
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny1 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨1,0⟩:G) ⟨73,45⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (obj ⟨1,0⟩ ⟨73,45⟩ ⟨1,0⟩ ⟨-4307794532,1718081100⟩) ⟨73,45⟩ ⟨-4307794532,1718081100⟩ := by
  apply noExit φ S _ _ _ vs1 [17] inject1 pre1 loc1
  intro i hi
  simp at hi
  · obtain rfl : i = ⟨17,by decide⟩ := Fin.ext hi
    exact cut42
end F204
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma done204 (clh : Squarefree ((⟨1,0⟩:G)*⟨73,45⟩) → Short ⟨1,0⟩ ⟨73,45⟩) : ¬ bad ⟨73,45⟩ := by
  have he : Squarefree (⟨1,0⟩:G) := (by exact IsUnit.squarefree (Zsqrtd.norm_eq_one_iff.mp (by decide)))
  have hf : Squarefree (⟨73,45⟩:G) := (sfTwo ⟨1,-1⟩ ⟨14,59⟩ (by decide) (cp (by decide)) (by decide) (sfPrime (by decide)))
  have hp : IsCoprime (⟨1,0⟩:G) ⟨73,45⟩ := (cp (by decide))
  have hh := clh (squarefree_mul_iff.mpr ⟨hp.isRelPrime,he,hf⟩)
  obtain ⟨K,_,_,φ,S⟩ := construct (by decide) he hf hp
    (lower hh (mul_ne_zero he.ne_zero hf.ne_zero))
  apply splitCase (e:=⟨1,0⟩) (f:=⟨73,45⟩) _ ⟨1,0⟩ ⟨1,0⟩ (by decide) (by decide)
    (by unfold multiple;decide)
  · exact F204.deny0 φ S
  · right; right; exact F204.deny1 φ S
namespace F205
def vs0 : List (Rep ⟨1,0⟩ ⟨61,61⟩) := [⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨3433,-2598⟩,⟨86,-203⟩,⟨598,-768⟩⟩,⟨-7,-8⟩,⟨⟨3433,-2598⟩,⟨86,-203⟩,⟨598,-768⟩⟩,⟨2,3⟩⟩,⟨⟨⟨5641,-4560⟩,⟨238,285⟩,⟨-1650,-165⟩⟩,⟨41,4⟩,⟨⟨5641,-4560⟩,⟨238,285⟩,⟨-1650,-165⟩⟩,⟨4,2⟩⟩,⟨⟨⟨-68672,19703⟩,⟨3640,910⟩,⟨-690,-16325⟩⟩,⟨-109,154⟩,⟨⟨-68672,19703⟩,⟨3640,910⟩,⟨-690,-16325⟩⟩,⟨10,38⟩⟩,⟨⟨⟨21533,44468⟩,⟨582,-2582⟩,⟨-9920,685⟩⟩,⟨78,127⟩,⟨⟨21533,44468⟩,⟨582,-2582⟩,⟨-9920,685⟩⟩,⟨39,-94⟩⟩,⟨⟨⟨5904,5917⟩,⟨-17,254⟩,⟨562,-530⟩⟩,⟨-156,61⟩,⟨⟨5904,5917⟩,⟨-17,254⟩,⟨562,-530⟩⟩,⟨15,-9⟩⟩,⟨⟨⟨0,-7199⟩,⟨-486,0⟩,⟨-353,353⟩⟩,⟨0,-113⟩,⟨⟨0,-7199⟩,⟨-486,0⟩,⟨-353,353⟩⟩,⟨-31,0⟩⟩,⟨⟨⟨-3240,1957⟩,⟨28,-38⟩,⟨413,-480⟩⟩,⟨-5,78⟩,⟨⟨-3240,1957⟩,⟨28,-38⟩,⟨413,-480⟩⟩,⟨45,-20⟩⟩,⟨⟨⟨-4241,-5124⟩,⟨-321,-118⟩,⟨-1232,-878⟩⟩,⟨-11,0⟩,⟨⟨-4241,-5124⟩,⟨-321,-118⟩,⟨-1232,-878⟩⟩,⟨0,-4⟩⟩,⟨⟨⟨10009,-11890⟩,⟨-742,561⟩,⟨2939,3771⟩⟩,⟨69,-26⟩,⟨⟨10009,-11890⟩,⟨-742,561⟩,⟨2939,3771⟩⟩,⟨-17,-33⟩⟩,⟨⟨⟨4560,-5641⟩,⟨285,238⟩,⟨-1650,165⟩⟩,⟨4,41⟩,⟨⟨4560,-5641⟩,⟨285,238⟩,⟨-1650,165⟩⟩,⟨-4,2⟩⟩,⟨⟨⟨-1957,3240⟩,⟨-38,28⟩,⟨413,480⟩⟩,⟨78,-5⟩,⟨⟨-1957,3240⟩,⟨-38,28⟩,⟨413,480⟩⟩,⟨38,53⟩⟩,⟨⟨⟨294,3599⟩,⟨39,-229⟩,⟨-878,-417⟩⟩,⟨79,-110⟩,⟨⟨294,3599⟩,⟨39,-229⟩,⟨-878,-417⟩⟩,⟨46,-53⟩⟩,⟨⟨⟨-7480,-831⟩,⟨51,-391⟩,⟨1019,1354⟩⟩,⟨9,-14⟩,⟨⟨-7480,-831⟩,⟨51,-391⟩,⟨1019,1354⟩⟩,⟨-1,8⟩⟩,⟨⟨⟨-5673,4238⟩,⟨-220,-249⟩,⟨1434,267⟩⟩,⟨63,50⟩,⟨⟨-5673,4238⟩,⟨-220,-249⟩,⟨1434,267⟩⟩,⟨-28,-13⟩⟩,⟨⟨⟨-19703,68672⟩,⟨910,3640⟩,⟨-690,16325⟩⟩,⟨154,-109⟩,⟨⟨-19703,68672⟩,⟨910,3640⟩,⟨-690,16325⟩⟩,⟨-10,38⟩⟩,⟨⟨⟨768,1237⟩,⟨47,-99⟩,⟨-575,199⟩⟩,⟨50,-63⟩,⟨⟨768,1237⟩,⟨47,-99⟩,⟨-575,199⟩⟩,⟨-21,-7⟩⟩,⟨⟨⟨831,7480⟩,⟨-391,51⟩,⟨1019,-1354⟩⟩,⟨-14,9⟩,⟨⟨831,7480⟩,⟨-391,51⟩,⟨1019,-1354⟩⟩,⟨1,8⟩⟩,⟨⟨⟨0,345⟩,⟨2,0⟩,⟨-52,52⟩⟩,⟨0,23⟩,⟨⟨0,345⟩,⟨2,0⟩,⟨-52,52⟩⟩,⟨-3,0⟩⟩,⟨⟨⟨84,203⟩,⟨-12,2⟩,⟨7,-29⟩⟩,⟨0,-23⟩,⟨⟨84,203⟩,⟨-12,2⟩,⟨7,-29⟩⟩,⟨-5,2⟩⟩,⟨⟨⟨21512,-11983⟩,⟨218,304⟩,⟨7058,1879⟩⟩,⟨-257,48⟩,⟨⟨21512,-11983⟩,⟨218,304⟩,⟨7058,1879⟩⟩,⟨-66,74⟩⟩,⟨⟨⟨6001,52562⟩,⟨1568,2005⟩,⟨4627,11147⟩⟩,⟨-171,226⟩,⟨⟨6001,52562⟩,⟨1568,2005⟩,⟨4627,11147⟩⟩,⟨-20,-10⟩⟩,⟨⟨⟨5673,4238⟩,⟨-220,249⟩,⟨-267,-1434⟩⟩,⟨-63,50⟩,⟨⟨5673,4238⟩,⟨-220,249⟩,⟨-267,-1434⟩⟩,⟨35,-37⟩⟩,⟨⟨⟨-84,203⟩,⟨-12,-2⟩,⟨29,-7⟩⟩,⟨0,-23⟩,⟨⟨-84,203⟩,⟨-12,-2⟩,⟨29,-7⟩⟩,⟨-5,-2⟩⟩,⟨⟨⟨0,-2549⟩,⟨-24,0⟩,⟨-251,251⟩⟩,⟨0,121⟩,⟨⟨0,-2549⟩,⟨-24,0⟩,⟨-251,251⟩⟩,⟨35,0⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre0 : ∀ i, prepared (1 : Cb (⟨1,0⟩:G) ⟨61,61⟩) ⟨61,61⟩ ⟨-3378385204,-3378385204⟩ (picked vs0 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject0 : ∀ i j, Arrives (picked vs0 i).w (picked vs0 j) → i=j := by
  apply injectTags _ (⟨10,87,17⟩ : Place 101) (⟨53,223,137⟩ : Place 281) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc0 : ∀ i : Fin 25, (test left ⟨61,61⟩ ⟨-3378385204,-3378385204⟩ (picked vs0 i).w && test right ⟨61,61⟩ ⟨-3378385204,-3378385204⟩ (picked vs0 i).w) = true → i.val ∈ [12] := by decide +kernel
def vs1 : List (Rep ⟨1,0⟩ ⟨61,61⟩) := [⟨⟨⟨-1,0⟩,⟨0,0⟩,⟨-1,-1⟩⟩,⟨3,0⟩,⟨⟨1,1⟩,⟨1,-1⟩,⟨0,0⟩⟩,⟨1,0⟩⟩,⟨⟨⟨-411821,-78262⟩,⟨6379,-16682⟩,⟨48267,56922⟩⟩,⟨-147,510⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨141,50⟩⟩,⟨⟨⟨24476,29129⟩,⟨-1530,1247⟩,⟨916,-8551⟩⟩,⟨12,-123⟩,⟨⟨0,-1⟩,⟨1,1⟩,⟨0,0⟩⟩,⟨-63,59⟩⟩,⟨⟨⟨-3372,-26327⟩,⟨2777,3005⟩,⟨3004,1276⟩⟩,⟨-408,795⟩,⟨⟨1,-1⟩,⟨-1,1⟩,⟨0,0⟩⟩,⟨621,-272⟩⟩,⟨⟨⟨336537,115472⟩,⟨-10023,-11817⟩,⟨-32855,66686⟩⟩,⟨-234,-381⟩,⟨⟨-1,1⟩,⟨1,1⟩,⟨0,0⟩⟩,⟨-115,204⟩⟩,⟨⟨⟨78262,411821⟩,⟨-16682,6379⟩,⟨48267,-56922⟩⟩,⟨510,-147⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨-141,50⟩⟩,⟨⟨⟨0,193967⟩,⟨6006,0⟩,⟨-22808,22808⟩⟩,⟨0,1473⟩,⟨⟨-1,1⟩,⟨1,1⟩,⟨0,0⟩⟩,⟨881,0⟩⟩,⟨⟨⟨1396,5373⟩,⟨921,-105⟩,⟨-4784,-1763⟩⟩,⟨15,-234⟩,⟨⟨-1,-1⟩,⟨-1,1⟩,⟨0,0⟩⟩,⟨-59,-69⟩⟩,⟨⟨⟨-10155,44286⟩,⟨675,2228⟩,⟨349,10243⟩⟩,⟨-33,0⟩,⟨⟨0,0⟩,⟨-1,1⟩,⟨0,0⟩⟩,⟨-11,9⟩⟩,⟨⟨⟨77648,-168843⟩,⟨-7102,4783⟩,⟨30398,24462⟩⟩,⟨-666,75⟩,⟨⟨1,1⟩,⟨0,-1⟩,⟨0,0⟩⟩,⟨197,234⟩⟩,⟨⟨⟨-29129,-24476⟩,⟨1247,-1530⟩,⟨916,8551⟩⟩,⟨-123,12⟩,⟨⟨0,1⟩,⟨-1,1⟩,⟨0,0⟩⟩,⟨63,59⟩⟩,⟨⟨⟨-5373,-1396⟩,⟨-105,921⟩,⟨-4784,1763⟩⟩,⟨-234,15⟩,⟨⟨-1,1⟩,⟨1,1⟩,⟨0,0⟩⟩,⟨59,-69⟩⟩,⟨⟨⟨-28232,-8357⟩,⟨422,1524⟩,⟨4183,-3476⟩⟩,⟨237,-330⟩,⟨⟨0,1⟩,⟨-1,1⟩,⟨0,0⟩⟩,⟨-198,11⟩⟩,⟨⟨⟨40222,5391⟩,⟨-284,1982⟩,⟨-5630,-6957⟩⟩,⟨-27,42⟩,⟨⟨-1,-1⟩,⟨0,1⟩,⟨0,0⟩⟩,⟨5,-15⟩⟩,⟨⟨⟨-24705,22602⟩,⟨-947,-1452⟩,⟨8477,1168⟩⟩,⟨189,150⟩,⟨⟨0,0⟩,⟨-1,-1⟩,⟨0,0⟩⟩,⟨-4,9⟩⟩,⟨⟨⟨-26327,-3372⟩,⟨-3005,-2777⟩,⟨-3004,1276⟩⟩,⟨-795,408⟩,⟨⟨-1,-1⟩,⟨-1,-1⟩,⟨0,0⟩⟩,⟨582,115⟩⟩,⟨⟨⟨-44286,10155⟩,⟨2228,675⟩,⟨349,-10243⟩⟩,⟨0,-33⟩,⟨⟨0,0⟩,⟨1,1⟩,⟨0,0⟩⟩,⟨11,9⟩⟩,⟨⟨⟨-5391,-40222⟩,⟨1982,-284⟩,⟨-5630,6957⟩⟩,⟨42,-27⟩,⟨⟨-1,1⟩,⟨0,1⟩,⟨0,0⟩⟩,⟨-5,-15⟩⟩,⟨⟨⟨0,-589⟩,⟨102,0⟩,⟨397,-397⟩⟩,⟨0,69⟩,⟨⟨-1,1⟩,⟨1,1⟩,⟨0,0⟩⟩,⟨14,0⟩⟩,⟨⟨⟨160,1261⟩,⟨-24,20⟩,⟨112,-258⟩⟩,⟨0,-69⟩,⟨⟨0,1⟩,⟨0,1⟩,⟨0,0⟩⟩,⟨-4,-6⟩⟩,⟨⟨⟨15576,-14613⟩,⟨-5397,-9241⟩,⟨-40553,-11408⟩⟩,⟨-771,144⟩,⟨⟨0,0⟩,⟨-1,1⟩,⟨0,0⟩⟩,⟨448,282⟩⟩,⟨⟨⟨-58433,102414⟩,⟨1574,7271⟩,⟨1890,24838⟩⟩,⟨-207,-78⟩,⟨⟨-1,-1⟩,⟨-1,0⟩,⟨0,0⟩⟩,⟨-61,-63⟩⟩,⟨⟨⟨-22602,24705⟩,⟨-1452,-947⟩,⟨8477,-1168⟩⟩,⟨150,189⟩,⟨⟨0,0⟩,⟨1,-1⟩,⟨0,0⟩⟩,⟨4,9⟩⟩,⟨⟨⟨-160,1261⟩,⟨-24,-20⟩,⟨258,-112⟩⟩,⟨0,-69⟩,⟨⟨-1,0⟩,⟨1,0⟩,⟨0,0⟩⟩,⟨-4,6⟩⟩,⟨⟨⟨0,5477⟩,⟨526,0⟩,⟨-2298,2298⟩⟩,⟨0,363⟩,⟨⟨-1,1⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨221,0⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre1 : ∀ i, prepared (obj ⟨1,0⟩ ⟨61,61⟩ ⟨1,2⟩ ⟨-3378385204,-3378385204⟩) ⟨61,61⟩ ⟨-3378385204,-3378385204⟩ (picked vs1 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject1 : ∀ i j, Arrives (picked vs1 i).w (picked vs1 j) → i=j := by
  apply injectTags _ (⟨10,87,17⟩ : Place 101) (⟨53,223,137⟩ : Place 281) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc1 : ∀ i : Fin 25, (test left ⟨61,61⟩ ⟨-3378385204,-3378385204⟩ (picked vs1 i).w && test right ⟨61,61⟩ ⟨-3378385204,-3378385204⟩ (picked vs1 i).w) = true → i.val ∈ [6] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut12 : Reject ⟨61,61⟩ ⟨-3378385204,-3378385204⟩ (3*(picked vs0 ⟨12,by decide⟩).t) (picked vs0 ⟨12,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨-3378385204,3378385204⟩ ⟨-3378385204,3378385204⟩ ⟨1,0⟩ _ ⟨⟨-449883429,-397140744⟩,⟨265040599,1423248228⟩,⟨-2004538124,171833155⟩⟩ 171265
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨6,5⟩:G)^5*(⟨6,-5⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨6,5⟩:G)^5*(⟨6,-5⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=61) (n:=7) (j:=38341462599456) (m:=(⟨6,5⟩:G)^5) (by decide) (by decide) (by decide) ⟨6,5⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-119,11487⟩ (by decide))) (loses (oddOk (p:=61) (n:=7) (j:=38341462599456) (m:=(⟨6,-5⟩:G)^5) (by decide) (by decide) (by decide) ⟨6,-5⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨8985,-848⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨1457,-59⟩,⟨1000,135⟩,⟨268,-283⟩⟩ ⟨⟨930,1160⟩,⟨215,-681⟩,⟨689,481⟩⟩ ⟨⟨113,550⟩,⟨-707,-129⟩,⟨-1309,1242⟩⟩ ⟨387,-63⟩ ⟨-180,297⟩ ⟨-980,218⟩ (by decide +kernel))
  case hb => exact cpCert ⟨1689192601,0⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut31 : Reject ⟨61,61⟩ ⟨-3378385204,-3378385204⟩ (3*(picked vs1 ⟨6,by decide⟩).t) (picked vs1 ⟨6,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨-3378385204,3378385204⟩ ⟨-3378385204,3378385204⟩ ⟨0,491⟩ _ ⟨⟨-162162489792,-352214197775⟩,⟨-1330004935790,266892431116⟩,⟨-405994900028,-675088365252⟩⟩ 847152
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨6,5⟩:G)^5*(⟨6,-5⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨6,5⟩:G)^5*(⟨6,-5⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=61) (n:=7) (j:=38341462599456) (m:=(⟨6,5⟩:G)^5) (by decide) (by decide) (by decide) ⟨6,5⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-119,11487⟩ (by decide))) (loses (oddOk (p:=61) (n:=7) (j:=38341462599456) (m:=(⟨6,-5⟩:G)^5) (by decide) (by decide) (by decide) ⟨6,-5⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨8985,-848⟩ (by decide)))
  case boosted =>
    unfold boost
    refine ⟨cpCert ⟨31,31⟩ (by decide +kernel),.inr ⟨divCert (by decide +kernel),
      cpCert ⟨0,4301457452⟩ (by decide +kernel),divCert (by decide +kernel),
      divCert (by decide +kernel),divCert (by decide +kernel)⟩⟩
  case cut => exact (rule _ _ _ ⟨⟨1690,1690⟩,⟨3033,-3033⟩,⟨9715,0⟩⟩ ⟨⟨-7862,0⟩,⟨0,-11031⟩,⟨3051,-3051⟩⟩ ⟨⟨-2944,-2944⟩,⟨-9910,9910⟩,⟨12678,0⟩⟩ ⟨2843,-1285⟩ ⟨-5287,-4732⟩ ⟨5438,8349⟩ (by decide +kernel))
  case hb => exact cpCert ⟨1689192601,0⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny0 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨1,0⟩:G) ⟨61,61⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (1 : Cb (⟨1,0⟩:G) ⟨61,61⟩) ⟨61,61⟩ ⟨-3378385204,-3378385204⟩ := by
  apply noExit φ S _ _ _ vs0 [12] inject0 pre0 loc0
  intro i hi
  simp at hi
  · obtain rfl : i = ⟨12,by decide⟩ := Fin.ext hi
    exact cut12
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny1 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨1,0⟩:G) ⟨61,61⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (obj ⟨1,0⟩ ⟨61,61⟩ ⟨1,2⟩ ⟨-3378385204,-3378385204⟩) ⟨61,61⟩ ⟨-3378385204,-3378385204⟩ := by
  apply noExit φ S _ _ _ vs1 [6] inject1 pre1 loc1
  intro i hi
  simp at hi
  · obtain rfl : i = ⟨6,by decide⟩ := Fin.ext hi
    exact cut31
end F205
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma done205 (clh : Squarefree ((⟨1,0⟩:G)*⟨61,61⟩) → Short ⟨1,0⟩ ⟨61,61⟩) : ¬ bad ⟨61,61⟩ := by
  have he : Squarefree (⟨1,0⟩:G) := (by exact IsUnit.squarefree (Zsqrtd.norm_eq_one_iff.mp (by decide)))
  have hf : Squarefree (⟨61,61⟩:G) := (sfTwo ⟨1,-1⟩ ⟨0,61⟩ (by decide) (cp (by decide)) (by decide) (sfTwo ⟨6,5⟩ ⟨5,6⟩ (by decide) (cpCert ⟨0,6⟩ (by decide)) (by decide) (sfPrime (by decide))))
  have hp : IsCoprime (⟨1,0⟩:G) ⟨61,61⟩ := (cp (by decide))
  have hh := clh (squarefree_mul_iff.mpr ⟨hp.isRelPrime,he,hf⟩)
  obtain ⟨K,_,_,φ,S⟩ := construct (by decide) he hf hp
    (lower hh (mul_ne_zero he.ne_zero hf.ne_zero))
  apply splitCase (e:=⟨1,0⟩) (f:=⟨61,61⟩) _ ⟨1,0⟩ ⟨1,2⟩ (by decide) (by decide)
    (by unfold multiple;decide)
  · exact F205.deny0 φ S
  · right; right; exact F205.deny1 φ S
namespace F206
def vs0 : List (Rep ⟨6,5⟩ ⟨1,-1⟩) := [⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-39,-64⟩,⟨-90,-127⟩,⟨-22,-84⟩⟩,⟨11,-4⟩,⟨⟨-39,-64⟩,⟨-90,-127⟩,⟨-22,-84⟩⟩,⟨-2,3⟩⟩,⟨⟨⟨-48,-517⟩,⟨10,-340⟩,⟨-116,-95⟩⟩,⟨23,20⟩,⟨⟨-48,-517⟩,⟨10,-340⟩,⟨-116,-95⟩⟩,⟨6,8⟩⟩,⟨⟨⟨228,-67⟩,⟨-1,-76⟩,⟨7,29⟩⟩,⟨-18,5⟩,⟨⟨228,-67⟩,⟨-1,-76⟩,⟨7,29⟩⟩,⟨6,-6⟩⟩,⟨⟨⟨37,-6⟩,⟨36,-2⟩,⟨6,-15⟩⟩,⟨2,-5⟩,⟨⟨37,-6⟩,⟨36,-2⟩,⟨6,-15⟩⟩,⟨1,2⟩⟩,⟨⟨⟨642,-625⟩,⟨259,315⟩,⟨-95,74⟩⟩,⟨-47,-28⟩,⟨⟨642,-625⟩,⟨259,315⟩,⟨-95,74⟩⟩,⟨14,12⟩⟩,⟨⟨⟨185,-86⟩,⟨52,20⟩,⟨12,-20⟩⟩,⟨5,14⟩,⟨⟨185,-86⟩,⟨52,20⟩,⟨12,-20⟩⟩,⟨6,0⟩⟩,⟨⟨⟨571,-896⟩,⟨-210,-235⟩,⟨101,77⟩⟩,⟨5,2⟩,⟨⟨571,-896⟩,⟨-210,-235⟩,⟨101,77⟩⟩,⟨1,1⟩⟩,⟨⟨⟨7,2⟩,⟨-1,-3⟩,⟨-1,2⟩⟩,⟨0,-1⟩,⟨⟨7,2⟩,⟨-1,-3⟩,⟨-1,2⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-58,107⟩,⟨21,-7⟩,⟨31,23⟩⟩,⟨0,-1⟩,⟨⟨-58,107⟩,⟨21,-7⟩,⟨31,23⟩⟩,⟨0,0⟩⟩,⟨⟨⟨45,28⟩,⟨-3,-14⟩,⟨-6,2⟩⟩,⟨-1,0⟩,⟨⟨45,28⟩,⟨-3,-14⟩,⟨-6,2⟩⟩,⟨0,0⟩⟩,⟨⟨⟨1,58⟩,⟨-16,13⟩,⟨-4,9⟩⟩,⟨-11,0⟩,⟨⟨1,58⟩,⟨-16,13⟩,⟨-4,9⟩⟩,⟨-1,-3⟩⟩,⟨⟨⟨346,135⟩,⟨117,91⟩,⟨83,14⟩⟩,⟨1,0⟩,⟨⟨346,135⟩,⟨117,91⟩,⟨83,14⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-840,-1055⟩,⟨-165,-481⟩,⟨-223,-176⟩⟩,⟨-7,12⟩,⟨⟨-840,-1055⟩,⟨-165,-481⟩,⟨-223,-176⟩⟩,⟨6,-1⟩⟩,⟨⟨⟨-2962,1701⟩,⟨935,1000⟩,⟨-154,-759⟩⟩,⟨-2,5⟩,⟨⟨-2962,1701⟩,⟨935,1000⟩,⟨-154,-759⟩⟩,⟨1,-3⟩⟩,⟨⟨⟨15,-68⟩,⟨16,13⟩,⟨-9,19⟩⟩,⟨13,-2⟩,⟨⟨15,-68⟩,⟨16,13⟩,⟨-9,19⟩⟩,⟨-1,1⟩⟩,⟨⟨⟨-155,260⟩,⟨16,-21⟩,⟨59,47⟩⟩,⟨-5,-14⟩,⟨⟨-155,260⟩,⟨16,-21⟩,⟨59,47⟩⟩,⟨-5,-4⟩⟩,⟨⟨⟨412,309⟩,⟨64,-200⟩,⟨-73,72⟩⟩,⟨21,-14⟩,⟨⟨412,309⟩,⟨64,-200⟩,⟨-73,72⟩⟩,⟨19,-1⟩⟩,⟨⟨⟨93,-46⟩,⟨-66,32⟩,⟨6,-19⟩⟩,⟨10,-1⟩,⟨⟨93,-46⟩,⟨-66,32⟩,⟨6,-19⟩⟩,⟨-3,1⟩⟩,⟨⟨⟨-407,148⟩,⟨47,165⟩,⟨16,-121⟩⟩,⟨-4,-11⟩,⟨⟨-407,148⟩,⟨47,165⟩,⟨16,-121⟩⟩,⟨-3,1⟩⟩,⟨⟨⟨48,-7⟩,⟨-10,-46⟩,⟨6,24⟩⟩,⟨-8,7⟩,⟨⟨48,-7⟩,⟨-10,-46⟩,⟨6,24⟩⟩,⟨-1,1⟩⟩,⟨⟨⟨23,-2⟩,⟨2,6⟩,⟨1,-1⟩⟩,⟨-5,-2⟩,⟨⟨23,-2⟩,⟨2,6⟩,⟨1,-1⟩⟩,⟨-1,0⟩⟩,⟨⟨⟨33,-24⟩,⟨-3,16⟩,⟨-9,-2⟩⟩,⟨1,0⟩,⟨⟨33,-24⟩,⟨-3,16⟩,⟨-9,-2⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-90,-149⟩,⟨-29,66⟩,⟨23,-12⟩⟩,⟨-8,-7⟩,⟨⟨-90,-149⟩,⟨-29,66⟩,⟨23,-12⟩⟩,⟨-3,-1⟩⟩,⟨⟨⟨17,-192⟩,⟨-67,-22⟩,⟨44,36⟩⟩,⟨11,0⟩,⟨⟨17,-192⟩,⟨-67,-22⟩,⟨44,36⟩⟩,⟨3,5⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre0 : ∀ i, prepared (1 : Cb (⟨6,5⟩:G) ⟨1,-1⟩) ⟨71,49⟩ ⟨-31344511444,-20247640996⟩ (picked vs0 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject0 : ∀ i j, Arrives (picked vs0 i).w (picked vs0 j) → i=j := by
  apply injectTags _ (⟨9,31,8⟩ : Place 41) (⟨50,12,12⟩ : Place 61) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc0 : ∀ i : Fin 25, (test left ⟨71,49⟩ ⟨-31344511444,-20247640996⟩ (picked vs0 i).w && test right ⟨71,49⟩ ⟨-31344511444,-20247640996⟩ (picked vs0 i).w) = true → i.val ∈ [6] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut6 : Reject ⟨71,49⟩ ⟨-31344511444,-20247640996⟩ (3*(picked vs0 ⟨6,by decide⟩).t) (picked vs0 ⟨6,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨-31344511444,-20247640996⟩ ⟨-31344511444,-20247640996⟩ ⟨1,0⟩ _ ⟨⟨3395525493,4096699062⟩,⟨23996875452,-5450613716⟩,⟨4926393256,-11701299808⟩⟩ 68261
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨6,5⟩:G)^11) ((⟨1,-1⟩:G)^5*(⟨6,5⟩:G)^11) (by decide) (by decide) (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=61) (n:=11) (j:=530869794859517231664) (m:=(⟨6,5⟩:G)^11) (by decide) (by decide) (by decide) ⟨6,5⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-2244993545,1326293184⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨-1092,468⟩,⟨-1034,657⟩,⟨2732,-1265⟩⟩ ⟨⟨1648,-2056⟩,⟨-2015,-104⟩,⟨-227,-1292⟩⟩ ⟨⟨616,-1072⟩,⟨1861,1681⟩,⟨1503,-926⟩⟩ ⟨921,33⟩ ⟨1085,-846⟩ ⟨-1381,671⟩ (by decide +kernel))
  case hb => exact cpCert ⟨12898038109,-2774217612⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny0 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨6,5⟩:G) ⟨1,-1⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (1 : Cb (⟨6,5⟩:G) ⟨1,-1⟩) ⟨71,49⟩ ⟨-31344511444,-20247640996⟩ := by
  apply noExit φ S _ _ _ vs0 [6] inject0 pre0 loc0
  intro i hi
  simp at hi
  · obtain rfl : i = ⟨6,by decide⟩ := Fin.ext hi
    exact cut6
end F206
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma done206 (clh : Squarefree ((⟨6,5⟩:G)*⟨1,-1⟩) → Short ⟨6,5⟩ ⟨1,-1⟩) : ¬ bad ⟨71,49⟩ := by
  have he : Squarefree (⟨6,5⟩:G) := (sfPrime (by decide))
  have hf : Squarefree (⟨1,-1⟩:G) := (sfPrime (by decide))
  have hp : IsCoprime (⟨6,5⟩:G) ⟨1,-1⟩ := (cp (by decide))
  have hh := clh (squarefree_mul_iff.mpr ⟨hp.isRelPrime,he,hf⟩)
  obtain ⟨K,_,_,φ,S⟩ := construct (by decide) he hf hp
    (lower hh (mul_ne_zero he.ne_zero hf.ne_zero))
  apply splitCase (e:=⟨6,5⟩) (f:=⟨1,-1⟩) _ ⟨6,5⟩ ⟨2,2⟩ (by decide) (by decide)
    (by unfold multiple;decide)
  · exact F206.deny0 φ S
  · right;left;unfold multiple;decide
namespace F207
def vs0 : List (Rep ⟨2,1⟩ ⟨17,-3⟩) := [⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-256,-555⟩,⟨63,26⟩,⟨-46,99⟩⟩,⟨-32,-3⟩,⟨⟨-256,-555⟩,⟨63,26⟩,⟨-46,99⟩⟩,⟨-20,-19⟩⟩,⟨⟨⟨-407,760⟩,⟨-78,109⟩,⟨28,220⟩⟩,⟨-7,58⟩,⟨⟨-407,760⟩,⟨-78,109⟩,⟨28,220⟩⟩,⟨8,-28⟩⟩,⟨⟨⟨139,-310⟩,⟨-65,16⟩,⟨105,18⟩⟩,⟨-5,18⟩,⟨⟨139,-310⟩,⟨-65,16⟩,⟨105,18⟩⟩,⟨-10,1⟩⟩,⟨⟨⟨-96,203⟩,⟨-45,-34⟩,⟨110,-1⟩⟩,⟨18,13⟩,⟨⟨-96,203⟩,⟨-45,-34⟩,⟨110,-1⟩⟩,⟨-1,-5⟩⟩,⟨⟨⟨-147,-2998⟩,⟨-1,300⟩,⟨1022,-318⟩⟩,⟨-61,-10⟩,⟨⟨-147,-2998⟩,⟨-1,300⟩,⟨1022,-318⟩⟩,⟨3,9⟩⟩,⟨⟨⟨8478,2753⟩,⟨-709,738⟩,⟨-905,-1733⟩⟩,⟨-48,17⟩,⟨⟨8478,2753⟩,⟨-709,738⟩,⟨-905,-1733⟩⟩,⟨22,-7⟩⟩,⟨⟨⟨-4680,9123⟩,⟨-688,-972⟩,⟨2247,-673⟩⟩,⟨4,-35⟩,⟨⟨-4680,9123⟩,⟨-688,-972⟩,⟨2247,-673⟩⟩,⟨-15,11⟩⟩,⟨⟨⟨-926,825⟩,⟨-95,24⟩,⟨-48,128⟩⟩,⟨8,47⟩,⟨⟨-926,825⟩,⟨-95,24⟩,⟨-48,128⟩⟩,⟨-5,-4⟩⟩,⟨⟨⟨-668,2233⟩,⟨-79,312⟩,⟨-10,548⟩⟩,⟨12,-67⟩,⟨⟨-668,2233⟩,⟨-79,312⟩,⟨-10,548⟩⟩,⟨8,27⟩⟩,⟨⟨⟨190,-7⟩,⟨97,-28⟩,⟨108,140⟩⟩,⟨-60,-17⟩,⟨⟨190,-7⟩,⟨97,-28⟩,⟨108,140⟩⟩,⟨-12,-33⟩⟩,⟨⟨⟨-398,-151⟩,⟨12,49⟩,⟨52,-79⟩⟩,⟨-6,-5⟩,⟨⟨-398,-151⟩,⟨12,49⟩,⟨52,-79⟩⟩,⟨1,0⟩⟩,⟨⟨⟨-570,-509⟩,⟨-30,110⟩,⟨190,-84⟩⟩,⟨14,-39⟩,⟨⟨-570,-509⟩,⟨-30,110⟩,⟨190,-84⟩⟩,⟨-3,4⟩⟩,⟨⟨⟨627,484⟩,⟨-68,28⟩,⟨53,-161⟩⟩,⟨19,40⟩,⟨⟨627,484⟩,⟨-68,28⟩,⟨53,-161⟩⟩,⟨9,6⟩⟩,⟨⟨⟨-3061,540⟩,⟨213,-522⟩,⟨447,807⟩⟩,⟨-1,0⟩,⟨⟨-3061,540⟩,⟨213,-522⟩,⟨447,807⟩⟩,⟨0,0⟩⟩,⟨⟨⟨685,-14⟩,⟨79,-5⟩,⟨149,-43⟩⟩,⟨-5,4⟩,⟨⟨685,-14⟩,⟨79,-5⟩,⟨149,-43⟩⟩,⟨2,0⟩⟩,⟨⟨⟨907,-128⟩,⟨-21,-76⟩,⟨-123,211⟩⟩,⟨-11,-34⟩,⟨⟨907,-128⟩,⟨-21,-76⟩,⟨-123,211⟩⟩,⟨-2,-5⟩⟩,⟨⟨⟨-617,-1078⟩,⟨-149,41⟩,⟨16,-8⟩⟩,⟨-65,18⟩,⟨⟨-617,-1078⟩,⟨-149,41⟩,⟨16,-8⟩⟩,⟨-46,-26⟩⟩,⟨⟨⟨-235,796⟩,⟨-70,45⟩,⟨-138,245⟩⟩,⟨29,-34⟩,⟨⟨-235,796⟩,⟨-70,45⟩,⟨-138,245⟩⟩,⟨8,-7⟩⟩,⟨⟨⟨297,104⟩,⟨-25,22⟩,⟨-31,-59⟩⟩,⟨-7,-8⟩,⟨⟨297,104⟩,⟨-25,22⟩,⟨-31,-59⟩⟩,⟨4,-4⟩⟩,⟨⟨⟨-167,68⟩,⟨0,-4⟩,⟨54,-4⟩⟩,⟨-23,12⟩,⟨⟨-167,68⟩,⟨0,-4⟩,⟨54,-4⟩⟩,⟨7,-4⟩⟩,⟨⟨⟨1052,-1443⟩,⟨-268,-11⟩,⟨217,439⟩⟩,⟨24,11⟩,⟨⟨1052,-1443⟩,⟨-268,-11⟩,⟨217,439⟩⟩,⟨6,1⟩⟩,⟨⟨⟨-12240,-4937⟩,⟨1109,-967⟩,⟨1216,2717⟩⟩,⟨65,-2⟩,⟨⟨-12240,-4937⟩,⟨1109,-967⟩,⟨1216,2717⟩⟩,⟨2,25⟩⟩,⟨⟨⟨-22486,-28655⟩,⟨-2694,-3194⟩,⟨-6562,-5033⟩⟩,⟨13,-28⟩,⟨⟨-22486,-28655⟩,⟨-2694,-3194⟩,⟨-6562,-5033⟩⟩,⟨5,-18⟩⟩,⟨⟨⟨98,-343⟩,⟨27,21⟩,⟨-56,48⟩⟩,⟨14,15⟩,⟨⟨98,-343⟩,⟨27,21⟩,⟨-56,48⟩⟩,⟨7,4⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre0 : ∀ i, prepared (1 : Cb (⟨2,1⟩:G) ⟨17,-3⟩) ⟨63,59⟩ ⟨-5000016908,-9473620244⟩ (picked vs0 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject0 : ∀ i j, Arrives (picked vs0 i).w (picked vs0 j) → i=j := by
  apply injectTags _ (⟨50,16,10⟩ : Place 61) (⟨10,2,23⟩ : Place 101) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc0 : ∀ i : Fin 25, (test left ⟨63,59⟩ ⟨-5000016908,-9473620244⟩ (picked vs0 i).w && test right ⟨63,59⟩ ⟨-5000016908,-9473620244⟩ (picked vs0 i).w) = true → i.val ∈ [0] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut0 : Reject ⟨63,59⟩ ⟨-5000016908,-9473620244⟩ (3*(picked vs0 ⟨0,by decide⟩).t) (picked vs0 ⟨0,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨-5000016908,-9473620244⟩ ⟨-3894730812,-2789444716⟩ ⟨1,0⟩ _ ⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩ 5757
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨2,1⟩:G)^11*(⟨10,7⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨2,1⟩:G)^10*(⟨10,7⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (lost5 (p:=⟨2,1⟩) (q:=⟨2,-1⟩) (fromPrime (by decide)) (by decide) (cpCert ⟨-1,0⟩ (by decide)) (special5 _ _) 10) (cpCert ⟨-360,419⟩ (by decide))) (loses (oddOk (p:=149) (n:=7) (j:=48587006549825760) (m:=(⟨10,7⟩:G)^5) (by decide) (by decide) (by decide) ⟨10,7⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-44327,21641⟩ (by decide)))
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
lemma deny0 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨2,1⟩:G) ⟨17,-3⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (1 : Cb (⟨2,1⟩:G) ⟨17,-3⟩) ⟨63,59⟩ ⟨-5000016908,-9473620244⟩ := by
  apply noExit φ S _ _ _ vs0 [0] inject0 pre0 loc0
  intro i hi
  simp at hi
  · obtain rfl : i = ⟨0,by decide⟩ := Fin.ext hi
    exact cut0
end F207
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma done207 (clh : Squarefree ((⟨2,1⟩:G)*⟨17,-3⟩) → Short ⟨2,1⟩ ⟨17,-3⟩) : ¬ bad ⟨63,59⟩ := by
  have he : Squarefree (⟨2,1⟩:G) := (sfPrime (by decide))
  have hf : Squarefree (⟨17,-3⟩:G) := (sfTwo ⟨1,-1⟩ ⟨10,7⟩ (by decide) (cp (by decide)) (by decide) (sfPrime (by decide)))
  have hp : IsCoprime (⟨2,1⟩:G) ⟨17,-3⟩ := (cp (by decide))
  have hh := clh (squarefree_mul_iff.mpr ⟨hp.isRelPrime,he,hf⟩)
  obtain ⟨K,_,_,φ,S⟩ := construct (by decide) he hf hp
    (lower hh (mul_ne_zero he.ne_zero hf.ne_zero))
  apply splitCase (e:=⟨2,1⟩) (f:=⟨17,-3⟩) _ ⟨2,1⟩ ⟨0,1⟩ (by decide) (by decide)
    (by unfold multiple;decide)
  · exact F207.deny0 φ S
  · right;left;unfold multiple;decide
namespace F208
def vs0 : List (Rep ⟨2,-1⟩ ⟨3,17⟩) := [⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨791,-1486⟩,⟨-49,-192⟩,⟨138,-351⟩⟩,⟨-17,18⟩,⟨⟨791,-1486⟩,⟨-49,-192⟩,⟨138,-351⟩⟩,⟨-1,-1⟩⟩,⟨⟨⟨-3329,3680⟩,⟨-115,558⟩,⟨-569,670⟩⟩,⟨25,-22⟩,⟨⟨-3329,3680⟩,⟨-115,558⟩,⟨-569,670⟩⟩,⟨-2,5⟩⟩,⟨⟨⟨-3368,1503⟩,⟨324,-21⟩,⟨-178,-682⟩⟩,⟨4,19⟩,⟨⟨-3368,1503⟩,⟨324,-21⟩,⟨-178,-682⟩⟩,⟨5,-1⟩⟩,⟨⟨⟨157,-638⟩,⟨73,7⟩,⟨-148,51⟩⟩,⟨2,-23⟩,⟨⟨157,-638⟩,⟨73,7⟩,⟨-148,51⟩⟩,⟨-10,5⟩⟩,⟨⟨⟨-308,-113⟩,⟨-37,-103⟩,⟨7,217⟩⟩,⟨22,-33⟩,⟨⟨-308,-113⟩,⟨-37,-103⟩,⟨7,217⟩⟩,⟨15,-1⟩⟩,⟨⟨⟨-811,-2020⟩,⟨178,-199⟩,⟨-220,574⟩⟩,⟨-45,52⟩,⟨⟨-811,-2020⟩,⟨178,-199⟩,⟨-220,574⟩⟩,⟨18,0⟩⟩,⟨⟨⟨-2208,-563⟩,⟨156,141⟩,⟨196,-345⟩⟩,⟨46,25⟩,⟨⟨-2208,-563⟩,⟨156,141⟩,⟨196,-345⟩⟩,⟨-9,2⟩⟩,⟨⟨⟨-1325,-7536⟩,⟨-713,-547⟩,⟨-592,-1707⟩⟩,⟨22,-35⟩,⟨⟨-1325,-7536⟩,⟨-713,-547⟩,⟨-592,-1707⟩⟩,⟨-4,6⟩⟩,⟨⟨⟨-334,803⟩,⟨-62,0⟩,⟨146,-120⟩⟩,⟨-10,-11⟩,⟨⟨-334,803⟩,⟨-62,0⟩,⟨146,-120⟩⟩,⟨-6,3⟩⟩,⟨⟨⟨2108,729⟩,⟨-225,-163⟩,⟨-322,431⟩⟩,⟨17,-18⟩,⟨⟨2108,729⟩,⟨-225,-163⟩,⟨-322,431⟩⟩,⟨-5,-8⟩⟩,⟨⟨⟨-1164,-4671⟩,⟨-26,507⟩,⟨1048,217⟩⟩,⟨6,-31⟩,⟨⟨-1164,-4671⟩,⟨-26,507⟩,⟨1048,217⟩⟩,⟨-12,2⟩⟩,⟨⟨⟨2419,2684⟩,⟨413,26⟩,⟨636,516⟩⟩,⟨1,-4⟩,⟨⟨2419,2684⟩,⟨413,26⟩,⟨636,516⟩⟩,⟨-1,0⟩⟩,⟨⟨⟨74,905⟩,⟨37,-5⟩,⟨-52,107⟩⟩,⟨5,-48⟩,⟨⟨74,905⟩,⟨37,-5⟩,⟨-52,107⟩⟩,⟨27,-20⟩⟩,⟨⟨⟨1919,2170⟩,⟨465,-48⟩,⟨605,140⟩⟩,⟨-99,4⟩,⟨⟨1919,2170⟩,⟨465,-48⟩,⟨605,140⟩⟩,⟨-30,19⟩⟩,⟨⟨⟨-1079,-1150⟩,⟨-164,20⟩,⟨-330,-194⟩⟩,⟨5,38⟩,⟨⟨-1079,-1150⟩,⟨-164,20⟩,⟨-330,-194⟩⟩,⟨-20,24⟩⟩,⟨⟨⟨-249,474⟩,⟨-14,-80⟩,⟨-137,-100⟩⟩,⟨-52,13⟩,⟨⟨-249,474⟩,⟨-14,-80⟩,⟨-137,-100⟩⟩,⟨-30,-5⟩⟩,⟨⟨⟨-3009,-3292⟩,⟨-23,686⟩,⟨754,233⟩⟩,⟨-47,-110⟩,⟨⟨-3009,-3292⟩,⟨-23,686⟩,⟨754,233⟩⟩,⟨38,-51⟩⟩,⟨⟨⟨72,-1747⟩,⟨169,-57⟩,⟨-361,217⟩⟩,⟨-22,57⟩,⟨⟨72,-1747⟩,⟨169,-57⟩,⟨-361,217⟩⟩,⟨22,7⟩⟩,⟨⟨⟨19,116⟩,⟨25,9⟩,⟨-9,37⟩⟩,⟨17,-18⟩,⟨⟨19,116⟩,⟨25,9⟩,⟨-9,37⟩⟩,⟨9,4⟩⟩,⟨⟨⟨-1751,5972⟩,⟨440,522⟩,⟨-254,935⟩⟩,⟨130,-59⟩,⟨⟨-1751,5972⟩,⟨440,522⟩,⟨-254,935⟩⟩,⟨47,-16⟩⟩,⟨⟨⟨-73,-510⟩,⟨49,-66⟩,⟨-124,161⟩⟩,⟨-29,6⟩,⟨⟨-73,-510⟩,⟨49,-66⟩,⟨-124,161⟩⟩,⟨2,-5⟩⟩,⟨⟨⟨3905,-13566⟩,⟨1501,28⟩,⟨-2681,1394⟩⟩,⟨-63,110⟩,⟨⟨3905,-13566⟩,⟨1501,28⟩,⟨-2681,1394⟩⟩,⟨-38,4⟩⟩,⟨⟨⟨694,725⟩,⟨127,3⟩,⟨174,137⟩⟩,⟨31,14⟩,⟨⟨694,725⟩,⟨127,3⟩,⟨174,137⟩⟩,⟨-7,-13⟩⟩,⟨⟨⟨710,2469⟩,⟨-11,-192⟩,⟨-500,112⟩⟩,⟨-8,-65⟩,⟨⟨710,2469⟩,⟨-11,-192⟩,⟨-500,112⟩⟩,⟨25,5⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre0 : ∀ i, prepared (1 : Cb (⟨2,-1⟩:G) ⟨3,17⟩) ⟨77,39⟩ ⟨-3264772292,10202495356⟩ (picked vs0 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject0 : ∀ i j, Arrives (picked vs0 i).w (picked vs0 j) → i=j := by
  apply injectTags _ (⟨10,41,50⟩ : Place 101) (⟨91,42,10⟩ : Place 101) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc0 : ∀ i : Fin 25, (test left ⟨77,39⟩ ⟨-3264772292,10202495356⟩ (picked vs0 i).w && test right ⟨77,39⟩ ⟨-3264772292,10202495356⟩ (picked vs0 i).w) = true → i.val ∈ [] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny0 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨2,-1⟩:G) ⟨3,17⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (1 : Cb (⟨2,-1⟩:G) ⟨3,17⟩) ⟨77,39⟩ ⟨-3264772292,10202495356⟩ := by
  apply noExit φ S _ _ _ vs0 [] inject0 pre0 loc0
  intro i hi
  simp at hi
end F208
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma done208 (clh : Squarefree ((⟨2,-1⟩:G)*⟨3,17⟩) → Short ⟨2,-1⟩ ⟨3,17⟩) : ¬ bad ⟨77,39⟩ := by
  have he : Squarefree (⟨2,-1⟩:G) := (sfPrime (by decide))
  have hf : Squarefree (⟨3,17⟩:G) := (sfTwo ⟨1,-1⟩ ⟨-7,10⟩ (by decide) (cp (by decide)) (by decide) (sfPrime (by decide)))
  have hp : IsCoprime (⟨2,-1⟩:G) ⟨3,17⟩ := (cp (by decide))
  have hh := clh (squarefree_mul_iff.mpr ⟨hp.isRelPrime,he,hf⟩)
  obtain ⟨K,_,_,φ,S⟩ := construct (by decide) he hf hp
    (lower hh (mul_ne_zero he.ne_zero hf.ne_zero))
  apply splitCase (e:=⟨2,-1⟩) (f:=⟨3,17⟩) _ ⟨2,-1⟩ ⟨2,0⟩ (by decide) (by decide)
    (by unfold multiple;decide)
  · exact F208.deny0 φ S
  · right;left;unfold multiple;decide
namespace F209
def vs0 : List (Rep ⟨1,0⟩ ⟨85,15⟩) := [⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-3097,14308⟩,⟨1000,-1253⟩,⟨63,2345⟩⟩,⟨-489,-136⟩,⟨⟨-3097,14308⟩,⟨1000,-1253⟩,⟨63,2345⟩⟩,⟨-77,-256⟩⟩,⟨⟨⟨1815,1018⟩,⟨-78,7⟩,⟨-77,-217⟩⟩,⟨5,28⟩,⟨⟨1815,1018⟩,⟨-78,7⟩,⟨-77,-217⟩⟩,⟨1,15⟩⟩,⟨⟨⟨81,-480⟩,⟨-24,-13⟩,⟨-16,-4⟩⟩,⟨31,-20⟩,⟨⟨81,-480⟩,⟨-24,-13⟩,⟨-16,-4⟩⟩,⟨-18,-6⟩⟩,⟨⟨⟨-29370,-4991⟩,⟨870,-1388⟩,⟨3208,6113⟩⟩,⟨95,-44⟩,⟨⟨-29370,-4991⟩,⟨870,-1388⟩,⟨3208,6113⟩⟩,⟨26,-42⟩⟩,⟨⟨⟨-869,-2366⟩,⟨8,-19⟩,⟨92,577⟩⟩,⟨-77,58⟩,⟨⟨-869,-2366⟩,⟨8,-19⟩,⟨92,577⟩⟩,⟨12,-8⟩⟩,⟨⟨⟨-6581,1666⟩,⟨136,354⟩,⟨773,-1481⟩⟩,⟨47,-178⟩,⟨⟨-6581,1666⟩,⟨136,354⟩,⟨773,-1481⟩⟩,⟨23,19⟩⟩,⟨⟨⟨-1085,-2362⟩,⟨-95,-19⟩,⟨-703,-432⟩⟩,⟨-10,-47⟩,⟨⟨-1085,-2362⟩,⟨-95,-19⟩,⟨-703,-432⟩⟩,⟨17,2⟩⟩,⟨⟨⟨6661,-1980⟩,⟨-285,-213⟩,⟨-276,1548⟩⟩,⟨1,0⟩,⟨⟨6661,-1980⟩,⟨-285,-213⟩,⟨-276,1548⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-20221,12980⟩,⟨-853,554⟩,⟨-4992,2285⟩⟩,⟨-71,60⟩,⟨⟨-20221,12980⟩,⟨-853,554⟩,⟨-4992,2285⟩⟩,⟨1,-27⟩⟩,⟨⟨⟨-5797,-2518⟩,⟨131,-77⟩,⟨747,802⟩⟩,⟨-34,-59⟩,⟨⟨-5797,-2518⟩,⟨131,-77⟩,⟨747,802⟩⟩,⟨16,20⟩⟩,⟨⟨⟨25152,36615⟩,⟨-796,2056⟩,⟨-1119,-1388⟩⟩,⟨-107,-520⟩,⟨⟨25152,36615⟩,⟨-796,2056⟩,⟨-1119,-1388⟩⟩,⟨-114,249⟩⟩,⟨⟨⟨25558,9337⟩,⟨-1315,1259⟩,⟨-1048,-10639⟩⟩,⟨481,176⟩,⟨⟨25558,9337⟩,⟨-1315,1259⟩,⟨-1048,-10639⟩⟩,⟨-116,108⟩⟩,⟨⟨⟨-449,1160⟩,⟨65,-28⟩,⟨-211,-245⟩⟩,⟨31,20⟩,⟨⟨-449,1160⟩,⟨65,-28⟩,⟨-211,-245⟩⟩,⟨14,-6⟩⟩,⟨⟨⟨921,-5766⟩,⟨-29,-317⟩,⟨-36,-1200⟩⟩,⟨-7,58⟩,⟨⟨921,-5766⟩,⟨-29,-317⟩,⟨-36,-1200⟩⟩,⟨-5,-8⟩⟩,⟨⟨⟨-144,-2101⟩,⟨142,55⟩,⟨-559,221⟩⟩,⟨48,-47⟩,⟨⟨-144,-2101⟩,⟨142,55⟩,⟨-559,221⟩⟩,⟨23,8⟩⟩,⟨⟨⟨-4917,-2658⟩,⟨51,255⟩,⟨973,-825⟩⟩,⟨61,-24⟩,⟨⟨-4917,-2658⟩,⟨51,255⟩,⟨973,-825⟩⟩,⟨-2,-34⟩⟩,⟨⟨⟨2532,-3583⟩,⟨116,-187⟩,⟨587,-828⟩⟩,⟨-46,31⟩,⟨⟨2532,-3583⟩,⟨116,-187⟩,⟨587,-828⟩⟩,⟨-2,17⟩⟩,⟨⟨⟨1615,3346⟩,⟨33,96⟩,⟨268,139⟩⟩,⟨-125,-16⟩,⟨⟨1615,3346⟩,⟨33,96⟩,⟨268,139⟩⟩,⟨24,42⟩⟩,⟨⟨⟨1563,1448⟩,⟨89,62⟩,⟨364,298⟩⟩,⟨21,4⟩,⟨⟨1563,1448⟩,⟨89,62⟩,⟨364,298⟩⟩,⟨6,1⟩⟩,⟨⟨⟨-1143,988⟩,⟨-44,-54⟩,⟨376,-44⟩⟩,⟨49,44⟩,⟨⟨-1143,988⟩,⟨-44,-54⟩,⟨376,-44⟩⟩,⟨20,-10⟩⟩,⟨⟨⟨1761,1580⟩,⟨-89,-26⟩,⟨418,-605⟩⟩,⟨-59,10⟩,⟨⟨1761,1580⟩,⟨-89,-26⟩,⟨418,-605⟩⟩,⟨-18,3⟩⟩,⟨⟨⟨0,-1⟩,⟨-3,3⟩,⟨-18,-6⟩⟩,⟨0,1⟩,⟨⟨0,-1⟩,⟨-3,3⟩,⟨-18,-6⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-21996,-10651⟩,⟨1099,-925⟩,⟨2835,7647⟩⟩,⟨-418,13⟩,⟨⟨-21996,-10651⟩,⟨1099,-925⟩,⟨2835,7647⟩⟩,⟨205,-90⟩⟩,⟨⟨⟨-674,1625⟩,⟨34,54⟩,⟨-108,71⟩⟩,⟨-29,40⟩,⟨⟨-674,1625⟩,⟨34,54⟩,⟨-108,71⟩⟩,⟨37,-9⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre0 : ∀ i, prepared (1 : Cb (⟨1,0⟩:G) ⟨85,15⟩) ⟨85,15⟩ ⟨3076787500,3671962500⟩ (picked vs0 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject0 : ∀ i j, Arrives (picked vs0 i).w (picked vs0 j) → i=j := by
  apply injectTags _ (⟨9,8,7⟩ : Place 41) (⟨32,40,9⟩ : Place 41) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc0 : ∀ i : Fin 25, (test left ⟨85,15⟩ ⟨3076787500,3671962500⟩ (picked vs0 i).w && test right ⟨85,15⟩ ⟨3076787500,3671962500⟩ (picked vs0 i).w) = true → i.val ∈ [0] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut0 : Reject ⟨85,15⟩ ⟨3076787500,3671962500⟩ (3*(picked vs0 ⟨0,by decide⟩).t) (picked vs0 ⟨0,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨3671962500,-3076787500⟩ ⟨734392500,-615357500⟩ ⟨1,0⟩ _ ⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩ 5757
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨2,-1⟩:G)^5*(⟨2,1⟩:G)^5*(⟨10,-7⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨2,-1⟩:G)^4*(⟨2,1⟩:G)^4*(⟨10,-7⟩:G)^5) (by decide) (by decide) (losses (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (lost5 (p:=⟨2,-1⟩) (q:=⟨2,1⟩) (fromPrime (by decide)) (by decide) (cpCert ⟨-1,0⟩ (by decide)) (otherFive _ _) 4) (cpCert ⟨2,-4⟩ (by decide))) (lost5 (p:=⟨2,1⟩) (q:=⟨2,-1⟩) (fromPrime (by decide)) (by decide) (cpCert ⟨-1,0⟩ (by decide)) (special5 _ _) 4) (cpCert ⟨-8,-10⟩ (by decide))) (loses (oddOk (p:=149) (n:=7) (j:=48587006549825760) (m:=(⟨10,-7⟩:G)^5) (by decide) (by decide) (by decide) ⟨10,-7⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨57864,-43485⟩ (by decide)))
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
lemma deny0 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨1,0⟩:G) ⟨85,15⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (1 : Cb (⟨1,0⟩:G) ⟨85,15⟩) ⟨85,15⟩ ⟨3076787500,3671962500⟩ := by
  apply noExit φ S _ _ _ vs0 [0] inject0 pre0 loc0
  intro i hi
  simp at hi
  · obtain rfl : i = ⟨0,by decide⟩ := Fin.ext hi
    exact cut0
end F209
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma done209 (clh : Squarefree ((⟨1,0⟩:G)*⟨85,15⟩) → Short ⟨1,0⟩ ⟨85,15⟩) : ¬ bad ⟨85,15⟩ := by
  have he : Squarefree (⟨1,0⟩:G) := (by exact IsUnit.squarefree (Zsqrtd.norm_eq_one_iff.mp (by decide)))
  have hf : Squarefree (⟨85,15⟩:G) := (sfTwo ⟨1,-1⟩ ⟨35,50⟩ (by decide) (cp (by decide)) (by decide) (sfTwo ⟨2,-1⟩ ⟨4,27⟩ (by decide) (cpCert ⟨12,4⟩ (by decide)) (by decide) (sfTwo ⟨2,1⟩ ⟨7,10⟩ (by decide) (cp (by decide)) (by decide) (sfPrime (by decide)))))
  have hp : IsCoprime (⟨1,0⟩:G) ⟨85,15⟩ := (cp (by decide))
  have hh := clh (squarefree_mul_iff.mpr ⟨hp.isRelPrime,he,hf⟩)
  obtain ⟨K,_,_,φ,S⟩ := construct (by decide) he hf hp
    (lower hh (mul_ne_zero he.ne_zero hf.ne_zero))
  apply splitCase (e:=⟨1,0⟩) (f:=⟨85,15⟩) _ ⟨1,0⟩ ⟨1,0⟩ (by decide) (by decide)
    (by unfold multiple;decide)
  · exact F209.deny0 φ S
  · right;left;unfold multiple;decide
namespace F210
def vs0 : List (Rep ⟨4,1⟩ ⟨5,1⟩) := [⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨172,81⟩,⟨39,9⟩,⟨42,9⟩⟩,⟨1,0⟩,⟨⟨172,81⟩,⟨39,9⟩,⟨42,9⟩⟩,⟨0,0⟩⟩,⟨⟨⟨1265,1132⟩,⟨-40,-3⟩,⟨214,106⟩⟩,⟨85,38⟩,⟨⟨1265,1132⟩,⟨-40,-3⟩,⟨214,106⟩⟩,⟨-1,12⟩⟩,⟨⟨⟨-341,-162⟩,⟨30,9⟩,⟨51,9⟩⟩,⟨1,0⟩,⟨⟨-341,-162⟩,⟨30,9⟩,⟨51,9⟩⟩,⟨0,0⟩⟩,⟨⟨⟨1,0⟩,⟨-3,0⟩,⟨3,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨-3,0⟩,⟨3,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-450,-269⟩,⟨19,108⟩,⟨91,-79⟩⟩,⟨10,1⟩,⟨⟨-450,-269⟩,⟨19,108⟩,⟨91,-79⟩⟩,⟨0,2⟩⟩,⟨⟨⟨18,511⟩,⟨22,111⟩,⟨34,119⟩⟩,⟨10,1⟩,⟨⟨18,511⟩,⟨22,111⟩,⟨34,119⟩⟩,⟨4,5⟩⟩,⟨⟨⟨1139,738⟩,⟨350,196⟩,⟨425,316⟩⟩,⟨-28,83⟩,⟨⟨1139,738⟩,⟨350,196⟩,⟨425,316⟩⟩,⟨-3,-24⟩⟩,⟨⟨⟨-98,-109⟩,⟨24,-18⟩,⟨0,26⟩⟩,⟨-6,5⟩,⟨⟨-98,-109⟩,⟨24,-18⟩,⟨0,26⟩⟩,⟨-2,-2⟩⟩,⟨⟨⟨18,-83⟩,⟨-12,13⟩,⟨18,6⟩⟩,⟨10,-3⟩,⟨⟨18,-83⟩,⟨-12,13⟩,⟨18,6⟩⟩,⟨-3,4⟩⟩,⟨⟨⟨-5,-106⟩,⟨-6,4⟩,⟨-33,-19⟩⟩,⟨7,18⟩,⟨⟨-5,-106⟩,⟨-6,4⟩,⟨-33,-19⟩⟩,⟨3,-16⟩⟩,⟨⟨⟨-1450,-515⟩,⟨206,-267⟩,⟨128,330⟩⟩,⟨20,3⟩,⟨⟨-1450,-515⟩,⟨206,-267⟩,⟨128,330⟩⟩,⟨5,6⟩⟩,⟨⟨⟨216,87⟩,⟨-17,-46⟩,⟨-33,41⟩⟩,⟨0,1⟩,⟨⟨216,87⟩,⟨-17,-46⟩,⟨-33,41⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-21,12⟩,⟨-7,2⟩,⟨-7,6⟩⟩,⟨-1,0⟩,⟨⟨-21,12⟩,⟨-7,2⟩,⟨-7,6⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-250,43⟩,⟨-15,-7⟩,⟨-9,38⟩⟩,⟨-15,2⟩,⟨⟨-250,43⟩,⟨-15,-7⟩,⟨-9,38⟩⟩,⟨-5,0⟩⟩,⟨⟨⟨211,208⟩,⟨4,-63⟩,⟨-59,31⟩⟩,⟨5,6⟩,⟨⟨211,208⟩,⟨4,-63⟩,⟨-59,31⟩⟩,⟨-1,5⟩⟩,⟨⟨⟨41,22⟩,⟨-5,13⟩,⟨-7,-5⟩⟩,⟨-5,4⟩,⟨⟨41,22⟩,⟨-5,13⟩,⟨-7,-5⟩⟩,⟨-3,0⟩⟩,⟨⟨⟨-910,227⟩,⟨13,-197⟩,⟨178,115⟩⟩,⟨1,0⟩,⟨⟨-910,227⟩,⟨13,-197⟩,⟨178,115⟩⟩,⟨0,0⟩⟩,⟨⟨⟨17,38⟩,⟨-8,1⟩,⟨4,-8⟩⟩,⟨1,0⟩,⟨⟨17,38⟩,⟨-8,1⟩,⟨4,-8⟩⟩,⟨0,0⟩⟩,⟨⟨⟨377,1046⟩,⟨124,199⟩,⟨136,211⟩⟩,⟨1,0⟩,⟨⟨377,1046⟩,⟨124,199⟩,⟨136,211⟩⟩,⟨0,0⟩⟩,⟨⟨⟨453,844⟩,⟨-221,-40⟩,⟨130,-268⟩⟩,⟨29,-10⟩,⟨⟨453,844⟩,⟨-221,-40⟩,⟨130,-268⟩⟩,⟨-15,0⟩⟩,⟨⟨⟨848,769⟩,⟨-207,127⟩,⟨-7,-266⟩⟩,⟨15,4⟩,⟨⟨848,769⟩,⟨-207,127⟩,⟨-7,-266⟩⟩,⟨5,0⟩⟩,⟨⟨⟨-669,612⟩,⟨-87,-159⟩,⟨187,17⟩⟩,⟨-3,-10⟩,⟨⟨-669,612⟩,⟨-87,-159⟩,⟨187,17⟩⟩,⟨4,-3⟩⟩,⟨⟨⟨926,-3⟩,⟨-60,184⟩,⟨-142,-154⟩⟩,⟨-10,-1⟩,⟨⟨926,-3⟩,⟨-60,184⟩,⟨-142,-154⟩⟩,⟨6,0⟩⟩,⟨⟨⟨-647,-820⟩,⟨-96,260⟩,⟨229,-8⟩⟩,⟨20,3⟩,⟨⟨-647,-820⟩,⟨-96,260⟩,⟨229,-8⟩⟩,⟨5,1⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre0 : ∀ i, prepared (1 : Cb (⟨4,1⟩:G) ⟨5,1⟩) ⟨67,55⟩ ⟨-17306253972,-10377420668⟩ (picked vs0 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject0 : ∀ i j, Arrives (picked vs0 i).w (picked vs0 j) → i=j := by
  apply injectTags _ (⟨9,12,22⟩ : Place 41) (⟨11,9,47⟩ : Place 61) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc0 : ∀ i : Fin 25, (test left ⟨67,55⟩ ⟨-17306253972,-10377420668⟩ (picked vs0 i).w && test right ⟨67,55⟩ ⟨-17306253972,-10377420668⟩ (picked vs0 i).w) = true → i.val ∈ [0, 7, 16] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut0 : Reject ⟨67,55⟩ ⟨-17306253972,-10377420668⟩ (3*(picked vs0 ⟨0,by decide⟩).t) (picked vs0 ⟨0,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨-10377420668,17306253972⟩ ⟨-10377420668,17306253972⟩ ⟨1,0⟩ _ ⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩ 5757
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨3,-2⟩:G)^5*(⟨4,1⟩:G)^11) ((⟨1,-1⟩:G)^5*(⟨3,-2⟩:G)^5*(⟨4,1⟩:G)^11) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=13) (n:=7) (j:=163146144) (m:=(⟨3,-2⟩:G)^5) (by decide) (by decide) (by decide) ⟨3,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨239,-29⟩ (by decide))) (loses (oddOk (p:=17) (n:=11) (j:=116524447445952) (m:=(⟨4,1⟩:G)^11) (by decide) (by decide) (by decide) ⟨4,1⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-306582,-362865⟩ (by decide)))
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
lemma cut7 : Reject ⟨67,55⟩ ⟨-17306253972,-10377420668⟩ (3*(picked vs0 ⟨7,by decide⟩).t) (picked vs0 ⟨7,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨-10377420668,17306253972⟩ ⟨-10377420668,17306253972⟩ ⟨1,0⟩ _ ⟨⟨642063866,9752754237⟩,⟨6017032184,6400045241⟩,⟨3359954445,7318820834⟩⟩ 156871
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨3,-2⟩:G)^5*(⟨4,1⟩:G)^11) ((⟨1,-1⟩:G)^5*(⟨3,-2⟩:G)^5*(⟨4,1⟩:G)^11) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=13) (n:=7) (j:=163146144) (m:=(⟨3,-2⟩:G)^5) (by decide) (by decide) (by decide) ⟨3,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨239,-29⟩ (by decide))) (loses (oddOk (p:=17) (n:=11) (j:=116524447445952) (m:=(⟨4,1⟩:G)^11) (by decide) (by decide) (by decide) ⟨4,1⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-306582,-362865⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨-98,-828⟩,⟨-1294,-302⟩,⟨-1290,-312⟩⟩ ⟨⟨-18,-2278⟩,⟨-1274,-383⟩,⟨1383,578⟩⟩ ⟨⟨-114,2793⟩,⟨-2178,-326⟩,⟨127,332⟩⟩ ⟨-941,558⟩ ⟨-445,-739⟩ ⟨468,2050⟩ (by decide +kernel))
  case hb => exact cpCert ⟨6090705989,-9958440764⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut16 : Reject ⟨67,55⟩ ⟨-17306253972,-10377420668⟩ (3*(picked vs0 ⟨16,by decide⟩).t) (picked vs0 ⟨16,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨-10377420668,17306253972⟩ ⟨-10377420668,17306253972⟩ ⟨1,0⟩ _ ⟨⟨-1768219,-7005438314⟩,⟨10827069483,-770237397⟩,⟨8440054997,3080675283⟩⟩ 37542
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨3,-2⟩:G)^5*(⟨4,1⟩:G)^11) ((⟨1,-1⟩:G)^5*(⟨3,-2⟩:G)^5*(⟨4,1⟩:G)^11) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=13) (n:=7) (j:=163146144) (m:=(⟨3,-2⟩:G)^5) (by decide) (by decide) (by decide) ⟨3,-2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨239,-29⟩ (by decide))) (loses (oddOk (p:=17) (n:=11) (j:=116524447445952) (m:=(⟨4,1⟩:G)^11) (by decide) (by decide) (by decide) ⟨4,1⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-306582,-362865⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨-604,-426⟩,⟨-2041,364⟩,⟨-1157,-516⟩⟩ ⟨⟨-1075,-9⟩,⟨2077,3⟩,⟨-1026,-1279⟩⟩ ⟨⟨-2062,-478⟩,⟨-1348,84⟩,⟨2116,306⟩⟩ ⟨918,1355⟩ ⟨-791,-549⟩ ⟨1108,-609⟩ (by decide +kernel))
  case hb => exact cpCert ⟨1110079393,2032267272⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny0 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨4,1⟩:G) ⟨5,1⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (1 : Cb (⟨4,1⟩:G) ⟨5,1⟩) ⟨67,55⟩ ⟨-17306253972,-10377420668⟩ := by
  apply noExit φ S _ _ _ vs0 [0, 7, 16] inject0 pre0 loc0
  intro i hi
  simp at hi
  rcases hi with hi|hi|hi
  · obtain rfl : i = ⟨0,by decide⟩ := Fin.ext hi
    exact cut0
  · obtain rfl : i = ⟨7,by decide⟩ := Fin.ext hi
    exact cut7
  · obtain rfl : i = ⟨16,by decide⟩ := Fin.ext hi
    exact cut16
end F210
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma done210 (clh : Squarefree ((⟨4,1⟩:G)*⟨5,1⟩) → Short ⟨4,1⟩ ⟨5,1⟩) : ¬ bad ⟨67,55⟩ := by
  have he : Squarefree (⟨4,1⟩:G) := (sfPrime (by decide))
  have hf : Squarefree (⟨5,1⟩:G) := (sfTwo ⟨1,-1⟩ ⟨2,3⟩ (by decide) (cp (by decide)) (by decide) (sfPrime (by decide)))
  have hp : IsCoprime (⟨4,1⟩:G) ⟨5,1⟩ := (cp (by decide))
  have hh := clh (squarefree_mul_iff.mpr ⟨hp.isRelPrime,he,hf⟩)
  obtain ⟨K,_,_,φ,S⟩ := construct (by decide) he hf hp
    (lower hh (mul_ne_zero he.ne_zero hf.ne_zero))
  apply splitCase (e:=⟨4,1⟩) (f:=⟨5,1⟩) _ ⟨4,1⟩ ⟨1,2⟩ (by decide) (by decide)
    (by unfold multiple;decide)
  · exact F210.deny0 φ S
  · right;left;unfold multiple;decide
namespace F211
def vs0 : List (Rep ⟨4,1⟩ ⟨5,-1⟩) := [⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨37,-326⟩,⟨-5,27⟩,⟨16,9⟩⟩,⟨-4,31⟩,⟨⟨37,-326⟩,⟨-5,27⟩,⟨16,9⟩⟩,⟨15,7⟩⟩,⟨⟨⟨-4,-5⟩,⟨-1,1⟩,⟨1,0⟩⟩,⟨-1,0⟩,⟨⟨-4,-5⟩,⟨-1,1⟩,⟨1,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨20,-13⟩,⟨0,5⟩,⟨-5,-2⟩⟩,⟨0,1⟩,⟨⟨20,-13⟩,⟨0,5⟩,⟨-5,-2⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-80,-53⟩,⟨-3,22⟩,⟨20,-10⟩⟩,⟨0,-1⟩,⟨⟨-80,-53⟩,⟨-3,22⟩,⟨20,-10⟩⟩,⟨0,0⟩⟩,⟨⟨⟨1946,-3277⟩,⟨445,-668⟩,⟨366,-778⟩⟩,⟨8,-7⟩,⟨⟨1946,-3277⟩,⟨445,-668⟩,⟨366,-778⟩⟩,⟨2,2⟩⟩,⟨⟨⟨97,-244⟩,⟨-25,-111⟩,⟨76,-104⟩⟩,⟨45,-8⟩,⟨⟨97,-244⟩,⟨-25,-111⟩,⟨76,-104⟩⟩,⟨22,-5⟩⟩,⟨⟨⟨-678,-859⟩,⟨71,129⟩,⟨53,-141⟩⟩,⟨-60,37⟩,⟨⟨-678,-859⟩,⟨71,129⟩,⟨53,-141⟩⟩,⟨7,35⟩⟩,⟨⟨⟨301,-618⟩,⟨78,40⟩,⟨-61,-83⟩⟩,⟨49,10⟩,⟨⟨301,-618⟩,⟨78,40⟩,⟨-61,-83⟩⟩,⟨-21,-24⟩⟩,⟨⟨⟨-147,-390⟩,⟨2,-55⟩,⟨-49,-38⟩⟩,⟨-5,22⟩,⟨⟨-147,-390⟩,⟨2,-55⟩,⟨-49,-38⟩⟩,⟨-11,3⟩⟩,⟨⟨⟨196,-583⟩,⟨180,-129⟩,⟨-20,94⟩⟩,⟨-14,-69⟩,⟨⟨196,-583⟩,⟨180,-129⟩,⟨-20,94⟩⟩,⟨-29,1⟩⟩,⟨⟨⟨281,-124⟩,⟨-5,37⟩,⟨-61,-6⟩⟩,⟨-6,1⟩,⟨⟨281,-124⟩,⟨-5,37⟩,⟨-61,-6⟩⟩,⟨0,1⟩⟩,⟨⟨⟨-1071,-540⟩,⟨-217,57⟩,⟨-126,-218⟩⟩,⟨81,20⟩,⟨⟨-1071,-540⟩,⟨-217,57⟩,⟨-126,-218⟩⟩,⟨-32,2⟩⟩,⟨⟨⟨542,471⟩,⟨106,104⟩,⟨126,96⟩⟩,⟨-14,9⟩,⟨⟨542,471⟩,⟨106,104⟩,⟨126,96⟩⟩,⟨9,0⟩⟩,⟨⟨⟨2462,-473⟩,⟨445,-44⟩,⟨468,-209⟩⟩,⟨-12,-35⟩,⟨⟨2462,-473⟩,⟨445,-44⟩,⟨468,-209⟩⟩,⟨13,-19⟩⟩,⟨⟨⟨363,-1156⟩,⟨1,-97⟩,⟨167,-128⟩⟩,⟨2,-37⟩,⟨⟨363,-1156⟩,⟨1,-97⟩,⟨167,-128⟩⟩,⟨14,-6⟩⟩,⟨⟨⟨-19,-72⟩,⟨-34,-14⟩,⟨17,30⟩⟩,⟨14,19⟩,⟨⟨-19,-72⟩,⟨-34,-14⟩,⟨17,30⟩⟩,⟨0,7⟩⟩,⟨⟨⟨107,52⟩,⟨16,-12⟩,⟨35,-20⟩⟩,⟨-20,-1⟩,⟨⟨107,52⟩,⟨16,-12⟩,⟨35,-20⟩⟩,⟨-2,-4⟩⟩,⟨⟨⟨387,-176⟩,⟨-122,11⟩,⟨53,34⟩⟩,⟨-25,-26⟩,⟨⟨387,-176⟩,⟨-122,11⟩,⟨53,34⟩⟩,⟨-1,-7⟩⟩,⟨⟨⟨-161,-190⟩,⟨22,-123⟩,⟨-101,-125⟩⟩,⟨1,-20⟩,⟨⟨-161,-190⟩,⟨22,-123⟩,⟨-101,-125⟩⟩,⟨-7,0⟩⟩,⟨⟨⟨396,-231⟩,⟨-6,91⟩,⟨-92,-37⟩⟩,⟨6,5⟩,⟨⟨396,-231⟩,⟨-6,91⟩,⟨-92,-37⟩⟩,⟨-4,2⟩⟩,⟨⟨⟨198,-243⟩,⟨-43,1⟩,⟨65,45⟩⟩,⟨4,25⟩,⟨⟨198,-243⟩,⟨-43,1⟩,⟨65,45⟩⟩,⟨6,-1⟩⟩,⟨⟨⟨-192,-177⟩,⟨-17,53⟩,⟨57,-23⟩⟩,⟨-6,-5⟩,⟨⟨-192,-177⟩,⟨-17,53⟩,⟨57,-23⟩⟩,⟨1,5⟩⟩,⟨⟨⟨3842,-4989⟩,⟨-1087,-259⟩,⟨441,1310⟩⟩,⟨29,-16⟩,⟨⟨3842,-4989⟩,⟨-1087,-259⟩,⟨441,1310⟩⟩,⟨15,-1⟩⟩,⟨⟨⟨-4223,-944⟩,⟨-682,-275⟩,⟨-769,115⟩⟩,⟨23,-98⟩,⟨⟨-4223,-944⟩,⟨-682,-275⟩,⟨-769,115⟩⟩,⟨-11,-28⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre0 : ∀ i, prepared (1 : Cb (⟨4,1⟩:G) ⟨5,-1⟩) ⟨83,25⟩ ⟨-2755724428,19990079268⟩ (picked vs0 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject0 : ∀ i j, Arrives (picked vs0 i).w (picked vs0 j) → i=j := by
  apply injectTags _ (⟨9,27,33⟩ : Place 41) (⟨10,23,76⟩ : Place 101) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc0 : ∀ i : Fin 25, (test left ⟨83,25⟩ ⟨-2755724428,19990079268⟩ (picked vs0 i).w && test right ⟨83,25⟩ ⟨-2755724428,19990079268⟩ (picked vs0 i).w) = true → i.val ∈ [] := by decide +kernel
def vs1 : List (Rep ⟨4,1⟩ ⟨5,-1⟩) := [⟨⟨⟨-1440,-5655⟩,⟨-154,927⟩,⟨467,231⟩⟩,⟨48,27⟩,⟨⟨0,0⟩,⟨-1,1⟩,⟨0,0⟩⟩,⟨9,-29⟩⟩,⟨⟨⟨3195,2802⟩,⟨-965,-68⟩,⟨289,-1250⟩⟩,⟨-33,42⟩,⟨⟨0,0⟩,⟨-1,0⟩,⟨0,0⟩⟩,⟨-1,-15⟩⟩,⟨⟨⟨5016,29667⟩,⟨4923,-3311⟩,⟨-6132,-1472⟩⟩,⟨-36,-159⟩,⟨⟨0,0⟩,⟨1,1⟩,⟨0,0⟩⟩,⟨-63,101⟩⟩,⟨⟨⟨-325,3704⟩,⟨-71,779⟩,⟨57,839⟩⟩,⟨33,-42⟩,⟨⟨1,0⟩,⟨-1,-1⟩,⟨0,0⟩⟩,⟨-49,6⟩⟩,⟨⟨⟨11574,2485⟩,⟨-969,2332⟩,⟨-1663,-1719⟩⟩,⟨-78,-213⟩,⟨⟨1,1⟩,⟨-1,1⟩,⟨0,0⟩⟩,⟨-53,-81⟩⟩,⟨⟨⟨-36974,38673⟩,⟨12375,3800⟩,⟨-3298,-12555⟩⟩,⟨-132,-93⟩,⟨⟨1,-1⟩,⟨-1,1⟩,⟨0,0⟩⟩,⟨35,-57⟩⟩,⟨⟨⟨547,-758⟩,⟨-119,7⟩,⟨101,205⟩⟩,⟨-27,48⟩,⟨⟨-1,0⟩,⟨0,-1⟩,⟨0,0⟩⟩,⟨-21,-10⟩⟩,⟨⟨⟨-7988,-16035⟩,⟨-1452,-3568⟩,⟨-1879,-3270⟩⟩,⟨57,150⟩,⟨⟨1,-1⟩,⟨-1,1⟩,⟨0,0⟩⟩,⟨2,27⟩⟩,⟨⟨⟨2009,-2418⟩,⟨-316,-881⟩,⟨-84,732⟩⟩,⟨93,-132⟩,⟨⟨-1,1⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨4,-51⟩⟩,⟨⟨⟨-4742,7073⟩,⟨1454,-1121⟩,⟨-463,-270⟩⟩,⟨-66,-69⟩,⟨⟨0,1⟩,⟨-1,1⟩,⟨0,0⟩⟩,⟨2,-9⟩⟩,⟨⟨⟨-51091,8144⟩,⟨4517,-10118⟩,⟨8113,8521⟩⟩,⟨63,102⟩,⟨⟨1,0⟩,⟨-1,0⟩,⟨0,0⟩⟩,⟨-27,-4⟩⟩,⟨⟨⟨-75218,3925⟩,⟨7975,13687⟩,⟨6170,-15830⟩⟩,⟨-90,-33⟩,⟨⟨-1,0⟩,⟨0,-1⟩,⟨0,0⟩⟩,⟨6,14⟩⟩,⟨⟨⟨-17960,-56881⟩,⟨-9038,8386⟩,⟨13546,1980⟩⟩,⟨-168,-87⟩,⟨⟨0,1⟩,⟨1,-1⟩,⟨0,0⟩⟩,⟨76,0⟩⟩,⟨⟨⟨104055,1408⟩,⟨-21692,-7185⟩,⟨726,6176⟩⟩,⟨-255,-48⟩,⟨⟨1,1⟩,⟨-1,-1⟩,⟨0,0⟩⟩,⟨-80,-69⟩⟩,⟨⟨⟨-2433,-112⟩,⟨-22,-341⟩,⟨-687,-538⟩⟩,⟨-93,-18⟩,⟨⟨-1,-1⟩,⟨-1,-1⟩,⟨0,0⟩⟩,⟨-48,-17⟩⟩,⟨⟨⟨-1209,-170⟩,⟨128,247⟩,⟨118,-249⟩⟩,⟨-27,-30⟩,⟨⟨1,1⟩,⟨1,-1⟩,⟨0,0⟩⟩,⟨-12,8⟩⟩,⟨⟨⟨-4931,-3384⟩,⟨-1512,-1972⟩,⟨-547,-1899⟩⟩,⟨-123,60⟩,⟨⟨1,-1⟩,⟨-1,1⟩,⟨0,0⟩⟩,⟨-28,45⟩⟩,⟨⟨⟨-416,2347⟩,⟨234,388⟩,⟨271,778⟩⟩,⟨-39,60⟩,⟨⟨-1,0⟩,⟨-1,0⟩,⟨0,0⟩⟩,⟨40,6⟩⟩,⟨⟨⟨-5505,2410⟩,⟨179,-1260⟩,⟨1189,707⟩⟩,⟨27,30⟩,⟨⟨1,1⟩,⟨0,1⟩,⟨0,0⟩⟩,⟨-18,-10⟩⟩,⟨⟨⟨10622,-3597⟩,⟨2102,-621⟩,⟨2268,-874⟩⟩,⟨-60,-39⟩,⟨⟨-1,1⟩,⟨-1,-1⟩,⟨0,0⟩⟩,⟨14,-18⟩⟩,⟨⟨⟨-429,1678⟩,⟨-222,-378⟩,⟨353,-22⟩⟩,⟨12,33⟩,⟨⟨1,1⟩,⟨1,0⟩,⟨0,0⟩⟩,⟨11,6⟩⟩,⟨⟨⟨-139,-1158⟩,⟨113,122⟩,⟨30,-293⟩⟩,⟨-57,-72⟩,⟨⟨-1,1⟩,⟨1,1⟩,⟨0,0⟩⟩,⟨-36,-23⟩⟩,⟨⟨⟨-1504,-5183⟩,⟨-817,780⟩,⟨1205,181⟩⟩,⟨-12,-33⟩,⟨⟨0,-1⟩,⟨0,-1⟩,⟨0,0⟩⟩,⟨5,9⟩⟩,⟨⟨⟨-404,-4155⟩,⟨-692,175⟩,⟨612,266⟩⟩,⟨30,99⟩,⟨⟨1,-1⟩,⟨-1,-1⟩,⟨0,0⟩⟩,⟨6,-8⟩⟩,⟨⟨⟨-2576,-3017⟩,⟨243,390⟩,⟨745,-1032⟩⟩,⟨102,-63⟩,⟨⟨-1,0⟩,⟨1,-1⟩,⟨0,0⟩⟩,⟨66,10⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre1 : ∀ i, prepared (obj ⟨4,1⟩ ⟨5,-1⟩ ⟨2,2⟩ ⟨-2755724428,19990079268⟩) ⟨83,25⟩ ⟨-2755724428,19990079268⟩ (picked vs1 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject1 : ∀ i j, Arrives (picked vs1 i).w (picked vs1 j) → i=j := by
  apply injectTags _ (⟨9,27,33⟩ : Place 41) (⟨10,23,76⟩ : Place 101) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc1 : ∀ i : Fin 25, (test left ⟨83,25⟩ ⟨-2755724428,19990079268⟩ (picked vs1 i).w && test right ⟨83,25⟩ ⟨-2755724428,19990079268⟩ (picked vs1 i).w) = true → i.val ∈ [] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny0 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨4,1⟩:G) ⟨5,-1⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (1 : Cb (⟨4,1⟩:G) ⟨5,-1⟩) ⟨83,25⟩ ⟨-2755724428,19990079268⟩ := by
  apply noExit φ S _ _ _ vs0 [] inject0 pre0 loc0
  intro i hi
  simp at hi
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny1 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨4,1⟩:G) ⟨5,-1⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (obj ⟨4,1⟩ ⟨5,-1⟩ ⟨2,2⟩ ⟨-2755724428,19990079268⟩) ⟨83,25⟩ ⟨-2755724428,19990079268⟩ := by
  apply noExit φ S _ _ _ vs1 [] inject1 pre1 loc1
  intro i hi
  simp at hi
end F211
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma done211 (clh : Squarefree ((⟨4,1⟩:G)*⟨5,-1⟩) → Short ⟨4,1⟩ ⟨5,-1⟩) : ¬ bad ⟨83,25⟩ := by
  have he : Squarefree (⟨4,1⟩:G) := (sfPrime (by decide))
  have hf : Squarefree (⟨5,-1⟩:G) := (sfTwo ⟨1,-1⟩ ⟨3,2⟩ (by decide) (cp (by decide)) (by decide) (sfPrime (by decide)))
  have hp : IsCoprime (⟨4,1⟩:G) ⟨5,-1⟩ := (cp (by decide))
  have hh := clh (squarefree_mul_iff.mpr ⟨hp.isRelPrime,he,hf⟩)
  obtain ⟨K,_,_,φ,S⟩ := construct (by decide) he hf hp
    (lower hh (mul_ne_zero he.ne_zero hf.ne_zero))
  apply splitCase (e:=⟨4,1⟩) (f:=⟨5,-1⟩) _ ⟨4,1⟩ ⟨2,2⟩ (by decide) (by decide)
    (by unfold multiple;decide)
  · exact F211.deny0 φ S
  · right; right; exact F211.deny1 φ S
namespace F212
def vs0 : List (Rep ⟨1,0⟩ ⟨85,17⟩) := [⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-6720,4319⟩,⟨380,143⟩,⟨-191,-1781⟩⟩,⟨-44,-19⟩,⟨⟨-6720,4319⟩,⟨380,143⟩,⟨-191,-1781⟩⟩,⟨15,19⟩⟩,⟨⟨⟨-3560,-8327⟩,⟨15,-423⟩,⟨-393,-668⟩⟩,⟨111,-140⟩,⟨⟨-3560,-8327⟩,⟨15,-423⟩,⟨-393,-668⟩⟩,⟨10,-7⟩⟩,⟨⟨⟨45,-1052⟩,⟨99,117⟩,⟨-461,11⟩⟩,⟨-41,106⟩,⟨⟨45,-1052⟩,⟨99,117⟩,⟨-461,11⟩⟩,⟨-77,39⟩⟩,⟨⟨⟨9858,-27601⟩,⟨1112,1003⟩,⟨-6440,1621⟩⟩,⟨-52,5⟩,⟨⟨9858,-27601⟩,⟨1112,1003⟩,⟨-6440,1621⟩⟩,⟨-29,-27⟩⟩,⟨⟨⟨2698,-2789⟩,⟨95,-153⟩,⟨583,-748⟩⟩,⟨75,-32⟩,⟨⟨2698,-2789⟩,⟨95,-153⟩,⟨583,-748⟩⟩,⟨25,-6⟩⟩,⟨⟨⟨-1158,1549⟩,⟨106,-2⟩,⟨-197,-396⟩⟩,⟨13,-38⟩,⟨⟨-1158,1549⟩,⟨106,-2⟩,⟨-197,-396⟩⟩,⟨4,9⟩⟩,⟨⟨⟨-28826,-112775⟩,⟨-1634,3213⟩,⟨16558,11688⟩⟩,⟨-542,-47⟩,⟨⟨-28826,-112775⟩,⟨-1634,3213⟩,⟨16558,11688⟩⟩,⟨-174,72⟩⟩,⟨⟨⟨-5608,-4891⟩,⟨367,318⟩,⟨275,-1397⟩⟩,⟨-174,-175⟩,⟨⟨-5608,-4891⟩,⟨367,318⟩,⟨275,-1397⟩⟩,⟨-52,-54⟩⟩,⟨⟨⟨60856,-48321⟩,⟨998,3089⟩,⟨-13836,-7216⟩⟩,⟨-338,57⟩,⟨⟨60856,-48321⟩,⟨998,3089⟩,⟨-13836,-7216⟩⟩,⟨-17,-31⟩⟩,⟨⟨⟨1104,-1275⟩,⟨-79,18⟩,⟨356,467⟩⟩,⟨-18,85⟩,⟨⟨1104,-1275⟩,⟨-79,18⟩,⟨356,467⟩⟩,⟨40,-6⟩⟩,⟨⟨⟨18996,-5263⟩,⟨398,514⟩,⟨6243,2708⟩⟩,⟨79,74⟩,⟨⟨18996,-5263⟩,⟨398,514⟩,⟨6243,2708⟩⟩,⟨-24,28⟩⟩,⟨⟨⟨-65531,50260⟩,⟨-1986,-3272⟩,⟨13185,3763⟩⟩,⟨377,248⟩,⟨⟨-65531,50260⟩,⟨-1986,-3272⟩,⟨13185,3763⟩⟩,⟨-47,-184⟩⟩,⟨⟨⟨17,3420⟩,⟨-74,91⟩,⟨189,221⟩⟩,⟨17,40⟩,⟨⟨17,3420⟩,⟨-74,91⟩,⟨189,221⟩⟩,⟨1,-34⟩⟩,⟨⟨⟨1078,633⟩,⟨1,-29⟩,⟨-265,-1⟩⟩,⟨-28,-15⟩,⟨⟨1078,633⟩,⟨1,-29⟩,⟨-265,-1⟩⟩,⟨-11,8⟩⟩,⟨⟨⟨-3418,2567⟩,⟨-104,-228⟩,⟨868,48⟩⟩,⟨-18,85⟩,⟨⟨-3418,2567⟩,⟨-104,-228⟩,⟨868,48⟩⟩,⟨9,-45⟩⟩,⟨⟨⟨-1288,-1715⟩,⟨-51,-41⟩,⟨-432,-184⟩⟩,⟨-20,-57⟩,⟨⟨-1288,-1715⟩,⟨-51,-41⟩,⟨-432,-184⟩⟩,⟨13,-1⟩⟩,⟨⟨⟨339,1836⟩,⟨64,-71⟩,⟨-407,-114⟩⟩,⟨-1,0⟩,⟨⟨339,1836⟩,⟨64,-71⟩,⟨-407,-114⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-6174,-5077⟩,⟨-186,6⟩,⟨2524,-2445⟩⟩,⟨-47,-342⟩,⟨⟨-6174,-5077⟩,⟨-186,6⟩,⟨2524,-2445⟩⟩,⟨176,60⟩⟩,⟨⟨⟨890,3201⟩,⟨36,-84⟩,⟨-185,-681⟩⟩,⟨-138,35⟩,⟨⟨890,3201⟩,⟨36,-84⟩,⟨-185,-681⟩⟩,⟨-11,63⟩⟩,⟨⟨⟨-13747,-796⟩,⟨-715,821⟩,⟨-561,2108⟩⟩,⟨-236,-115⟩,⟨⟨-13747,-796⟩,⟨-715,821⟩,⟨-561,2108⟩⟩,⟨-22,71⟩⟩,⟨⟨⟨27648,10897⟩,⟨-142,1445⟩,⟨-2349,-3064⟩⟩,⟨-156,-391⟩,⟨⟨27648,10897⟩,⟨-142,1445⟩,⟨-2349,-3064⟩⟩,⟨-136,142⟩⟩,⟨⟨⟨-710,-7701⟩,⟨122,-70⟩,⟨-292,455⟩⟩,⟨-123,-170⟩,⟨⟨-710,-7701⟩,⟨122,-70⟩,⟨-292,455⟩⟩,⟨-37,131⟩⟩,⟨⟨⟨-1222,-4001⟩,⟨148,-106⟩,⟨71,131⟩⟩,⟨-106,-95⟩,⟨⟨-1222,-4001⟩,⟨148,-106⟩,⟨71,131⟩⟩,⟨48,5⟩⟩,⟨⟨⟨-16571,-3414⟩,⟨-145,119⟩,⟨-2756,2462⟩⟩,⟨-263,-62⟩,⟨⟨-16571,-3414⟩,⟨-145,119⟩,⟨-2756,2462⟩⟩,⟨125,-58⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre0 : ∀ i, prepared (1 : Cb (⟨1,0⟩:G) ⟨85,17⟩) ⟨85,17⟩ ⟨2697728300,4083508732⟩ (picked vs0 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject0 : ∀ i j, Arrives (picked vs0 i).w (picked vs0 j) → i=j := by
  apply injectTags _ (⟨32,9,38⟩ : Place 41) (⟨11,41,23⟩ : Place 61) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc0 : ∀ i : Fin 25, (test left ⟨85,17⟩ ⟨2697728300,4083508732⟩ (picked vs0 i).w && test right ⟨85,17⟩ ⟨2697728300,4083508732⟩ (picked vs0 i).w) = true → i.val ∈ [] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny0 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨1,0⟩:G) ⟨85,17⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (1 : Cb (⟨1,0⟩:G) ⟨85,17⟩) ⟨85,17⟩ ⟨2697728300,4083508732⟩ := by
  apply noExit φ S _ _ _ vs0 [] inject0 pre0 loc0
  intro i hi
  simp at hi
end F212
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma done212 (clh : Squarefree ((⟨1,0⟩:G)*⟨85,17⟩) → Short ⟨1,0⟩ ⟨85,17⟩) : ¬ bad ⟨85,17⟩ := by
  have he : Squarefree (⟨1,0⟩:G) := (by exact IsUnit.squarefree (Zsqrtd.norm_eq_one_iff.mp (by decide)))
  have hf : Squarefree (⟨85,17⟩:G) := (sfTwo ⟨1,-1⟩ ⟨34,51⟩ (by decide) (cp (by decide)) (by decide) (sfTwo ⟨3,-2⟩ ⟨0,17⟩ (by decide) (cp (by decide)) (by decide) (sfTwo ⟨4,-1⟩ ⟨-1,4⟩ (by decide) (cpCert ⟨-2,0⟩ (by decide)) (by decide) (sfPrime (by decide)))))
  have hp : IsCoprime (⟨1,0⟩:G) ⟨85,17⟩ := (cp (by decide))
  have hh := clh (squarefree_mul_iff.mpr ⟨hp.isRelPrime,he,hf⟩)
  obtain ⟨K,_,_,φ,S⟩ := construct (by decide) he hf hp
    (lower hh (mul_ne_zero he.ne_zero hf.ne_zero))
  apply splitCase (e:=⟨1,0⟩) (f:=⟨85,17⟩) _ ⟨1,0⟩ ⟨1,1⟩ (by decide) (by decide)
    (by unfold multiple;decide)
  · exact F212.deny0 φ S
  · right;left;unfold multiple;decide
end ST.Cb
