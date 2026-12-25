import Conjectures.GaussianBeal.SeventeenFour.Common

namespace SF
open NumberField
open NumberField.Units
namespace Cb

namespace F41
def vs0 : List (Rep ⟨3,2⟩ ⟨0,1⟩) := [⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-1,2⟩,⟨-1,-1⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨-1,2⟩,⟨-1,-1⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-3,-4⟩,⟨6,-2⟩,⟨-2,0⟩⟩,⟨1,0⟩,⟨⟨-3,-4⟩,⟨6,-2⟩,⟨-2,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨12,0⟩,⟨-1,-9⟩,⟨1,-2⟩⟩,⟨4,-1⟩,⟨⟨12,0⟩,⟨-1,-9⟩,⟨1,-2⟩⟩,⟨0,-2⟩⟩,⟨⟨⟨4,-3⟩,⟨-1,-3⟩,⟨0,-2⟩⟩,⟨0,-1⟩,⟨⟨4,-3⟩,⟨-1,-3⟩,⟨0,-2⟩⟩,⟨0,0⟩⟩,⟨⟨⟨1,-1⟩,⟨-1,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,-1⟩,⟨-1,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨1,3⟩,⟨-1,-2⟩,⟨-1,1⟩⟩,⟨1,0⟩,⟨⟨1,3⟩,⟨-1,-2⟩,⟨-1,1⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-11,5⟩,⟨7,-4⟩,⟨-4,-4⟩⟩,⟨1,0⟩,⟨⟨-11,5⟩,⟨7,-4⟩,⟨-4,-4⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-23,-43⟩,⟨17,24⟩,⟨15,-15⟩⟩,⟨1,0⟩,⟨⟨-23,-43⟩,⟨17,24⟩,⟨15,-15⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-11,5⟩,⟨1,8⟩,⟨-1,5⟩⟩,⟨1,0⟩,⟨⟨-11,5⟩,⟨1,8⟩,⟨-1,5⟩⟩,⟨0,0⟩⟩,⟨⟨⟨0,-2⟩,⟨-2,2⟩,⟨0,1⟩⟩,⟨1,0⟩,⟨⟨0,-2⟩,⟨-2,2⟩,⟨0,1⟩⟩,⟨0,0⟩⟩,⟨⟨⟨5,7⟩,⟨-4,-4⟩,⟨-2,3⟩⟩,⟨1,0⟩,⟨⟨5,7⟩,⟨-4,-4⟩,⟨-2,3⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-26,20⟩,⟨14,-16⟩,⟨-12,-7⟩⟩,⟨1,0⟩,⟨⟨-26,20⟩,⟨14,-16⟩,⟨-12,-7⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-2,-1⟩,⟨4,-4⟩,⟨3,3⟩⟩,⟨0,-1⟩,⟨⟨-2,-1⟩,⟨4,-4⟩,⟨3,3⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-9,22⟩,⟨-15,5⟩,⟨5,-9⟩⟩,⟨-1,0⟩,⟨⟨-9,22⟩,⟨-15,5⟩,⟨5,-9⟩⟩,⟨0,0⟩⟩,⟨⟨⟨2,14⟩,⟨-6,7⟩,⟨0,-6⟩⟩,⟨0,1⟩,⟨⟨2,14⟩,⟨-6,7⟩,⟨0,-6⟩⟩,⟨0,0⟩⟩,⟨⟨⟨17,14⟩,⟨-13,-7⟩,⟨-3,9⟩⟩,⟨1,0⟩,⟨⟨17,14⟩,⟨-13,-7⟩,⟨-3,9⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-2,4⟩,⟨-7,7⟩,⟨2,1⟩⟩,⟨5,-2⟩,⟨⟨-2,4⟩,⟨-7,7⟩,⟨2,1⟩⟩,⟨-3,-2⟩⟩,⟨⟨⟨-12,2⟩,⟨-2,7⟩,⟨-2,4⟩⟩,⟨0,1⟩,⟨⟨-12,2⟩,⟨-2,7⟩,⟨-2,4⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-4,-2⟩,⟨-1,-2⟩,⟨1,1⟩⟩,⟨-1,0⟩,⟨⟨-4,-2⟩,⟨-1,-2⟩,⟨1,1⟩⟩,⟨0,0⟩⟩,⟨⟨⟨0,2⟩,⟨-1,1⟩,⟨0,-1⟩⟩,⟨-1,0⟩,⟨⟨0,2⟩,⟨-1,1⟩,⟨0,-1⟩⟩,⟨0,0⟩⟩,⟨⟨⟨5,7⟩,⟨-1,5⟩,⟨-2,-3⟩⟩,⟨1,0⟩,⟨⟨5,7⟩,⟨-1,5⟩,⟨-2,-3⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-32,-10⟩,⟨-7,-19⟩,⟨12,5⟩⟩,⟨1,0⟩,⟨⟨-32,-10⟩,⟨-7,-19⟩,⟨12,5⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-28,-2⟩,⟨-7,17⟩,⟨-8,9⟩⟩,⟨1,0⟩,⟨⟨-28,-2⟩,⟨-7,17⟩,⟨-8,9⟩⟩,⟨0,0⟩⟩,⟨⟨⟨1,-1⟩,⟨-1,-1⟩,⟨0,-1⟩⟩,⟨1,0⟩,⟨⟨1,-1⟩,⟨-1,-1⟩,⟨0,-1⟩⟩,⟨0,0⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma pre0 : ∀ i, prepared (1 : Cb (⟨3,2⟩:G) ⟨0,1⟩) ⟨34,14⟩ ⟨273885440,399860992⟩ (picked vs0 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma inject0 : ∀ i j, Arrives (picked vs0 i).w (picked vs0 j) → i=j := by
  apply injectTags _ (⟨9,8,39⟩ : Place 41) (⟨32,7,31⟩ : Place 41) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma loc0 : ∀ i : Fin 25, (test left ⟨34,14⟩ ⟨273885440,399860992⟩ (picked vs0 i).w && test right ⟨34,14⟩ ⟨273885440,399860992⟩ (picked vs0 i).w) = true → i.val ∈ [0, 21] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma cut0 : Reject ⟨34,14⟩ ⟨273885440,399860992⟩ (3*(picked vs0 0).t) (picked vs0 0).w := by
  apply rejectLarge _ _ _ ⟨399860992,-273885440⟩ ⟨399860992,-273885440⟩ _ ⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩ 1384
  case ho => exact fixLost ((⟨1,-1⟩:G)^17*(⟨3,2⟩:G)^11) ((⟨1,-1⟩:G)^17*(⟨3,2⟩:G)^11) (by decide) (by decide) (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^17) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=13) (n:=11) (j:=4659617024496) (m:=(⟨3,2⟩:G)^11) (by decide) (by decide) (by decide) ⟨3,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨446822,-355353⟩ (by decide)))
  case cut => exact (scalarRule _ _ (by decide))
  case hb => exact cpCert ⟨1,0⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma cut21 : Reject ⟨34,14⟩ ⟨273885440,399860992⟩ (3*(picked vs0 21).t) (picked vs0 21).w := by
  apply rejectLarge _ _ _ ⟨399860992,-273885440⟩ ⟨399860992,-273885440⟩ _ ⟨⟨-121151683,-176448175⟩,⟨112661467,-37133209⟩,⟨267308322,103398293⟩⟩ 3532
  case ho => exact fixLost ((⟨1,-1⟩:G)^17*(⟨3,2⟩:G)^11) ((⟨1,-1⟩:G)^17*(⟨3,2⟩:G)^11) (by decide) (by decide) (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^17) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=13) (n:=11) (j:=4659617024496) (m:=(⟨3,2⟩:G)^11) (by decide) (by decide) (by decide) ⟨3,2⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨446822,-355353⟩ (by decide)))
  case cut => exact (rule _ _ _ ⟨⟨-180,-243⟩,⟨-100,-483⟩,⟨56,88⟩⟩ ⟨⟨-186,29⟩,⟨-181,175⟩,⟨-499,79⟩⟩ ⟨⟨177,930⟩,⟨246,-979⟩,⟨-648,-278⟩⟩ ⟨-122,16⟩ ⟨-247,-106⟩ ⟨454,-701⟩ (by decide +kernel))
  case hb => exact cpCert ⟨1,0⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma deny0 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨3,2⟩:G) ⟨0,1⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (1 : Cb (⟨3,2⟩:G) ⟨0,1⟩) ⟨34,14⟩ ⟨273885440,399860992⟩ := by
  apply noExit φ S _ _ _ vs0 [0, 21] inject0 pre0 loc0
  intro i hi
  simp at hi
  rcases hi with hi|hi
  · obtain rfl : i = 0 := by omega
    exact cut0
  · obtain rfl : i = 21 := by omega
    exact cut21
end F41

set_option maxRecDepth 18000 in
set_option maxHeartbeats 12000000 in
def L41 : Deck := (3762169599991346947516772250165441536972020867384086986851161224334849424543616744725667877672543395175206043398109998518417003342271360448378004217097928783396628785985154140664059156106826452059192284509603307693586684893134629181348380672 + ((4042693968314925197622576976299434349777777106100007163427600245633403780267614648926209) <<< 800),20)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
lemma rows41n0 : Steps ⟨3,2⟩ ⟨0,1⟩ L41 3 21 :=
  checked [141289400009089,141289383296640,141289400009087,422764393562241,1830139243626880,2111614220272254,2393089230602622,422764376850818,1831238771966335,1829044043677821,1831238788677764,1829039765553278,422764376850814,2111614236982655,423863888413056,2674564190536318,2391994013877121,1831238788677505] (by decide +kernel)
lemma steps41 : Steps ⟨3,2⟩ ⟨0,1⟩ L41 3 (L41.2+1) := rows41n0
set_option maxRecDepth 30000 in
set_option maxHeartbeats 200000000 in
lemma rank41 : matrixOK ⟨3,2⟩ ⟨0,1⟩ L41 (8073125096438333822, 1) (0, 2) := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
def idx41 : List ℕ := [1,6,3,0,0,0,0,0,0,0,0,0,0,0,0,0,9,0,4,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,5,0,20,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,218152971,14,0,0,0,0,0,0,0,0,0,0,0,0,0,302059536,19,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 200000000 in
lemma visited41 : visit ⟨3,2⟩ ⟨0,1⟩ L41 pool idx41 := by decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 10000000 in
lemma field41 (sq : Squarefree ((⟨3,2⟩:G)*⟨0,1⟩)) : Short ⟨3,2⟩ ⟨0,1⟩ := by
  apply checkedClass _ _ ⟨0,-1⟩ L41 idx41 (8073125096438333822, 1) (0, 2) sq (by unfold multiple;decide)
    (by decide) (by decide) rank41 steps41 visited41
  left; decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma done41 : ¬ bad ⟨34,14⟩ := by
  have he : Squarefree (⟨3,2⟩:G) := (sfPrime (by decide))
  have hf : Squarefree (⟨0,1⟩:G) := (by exact IsUnit.squarefree (Zsqrtd.norm_eq_one_iff.mp (by decide)))
  have hp : IsCoprime (⟨3,2⟩:G) ⟨0,1⟩ := (cp (by decide))
  have hh := field41 (squarefree_mul_iff.mpr ⟨hp.isRelPrime,he,hf⟩)
  obtain ⟨K,_,_,φ,S⟩ := construct (by decide) he hf hp
    (lower hh (mul_ne_zero he.ne_zero hf.ne_zero))
  apply splitCase (e:=⟨3,2⟩) (f:=⟨0,1⟩) _ ⟨4,-6⟩ ⟨1,1⟩ (by decide) (by decide)
    (by unfold multiple;decide)
  · exact F41.deny0 φ S
  · right;left;unfold multiple;decide

end Cb
end SF
