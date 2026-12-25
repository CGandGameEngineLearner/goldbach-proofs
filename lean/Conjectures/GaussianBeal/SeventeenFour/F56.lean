import Conjectures.GaussianBeal.SeventeenFour.Common

namespace SF
open NumberField
open NumberField.Units
namespace Cb

namespace F57
def vs0 : List (Rep ⟨2,-1⟩ ⟨1,0⟩) := [⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨2,-4⟩,⟨2,-3⟩,⟨2,-2⟩⟩,⟨-1,0⟩,⟨⟨2,-4⟩,⟨2,-3⟩,⟨2,-2⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-59,-59⟩,⟨-78,111⟩,⟨94,-32⟩⟩,⟨9,4⟩,⟨⟨-59,-59⟩,⟨-78,111⟩,⟨94,-32⟩⟩,⟨-4,2⟩⟩,⟨⟨⟨3,9⟩,⟨-5,1⟩,⟨-1,0⟩⟩,⟨-1,-4⟩,⟨⟨3,9⟩,⟨-5,1⟩,⟨-1,0⟩⟩,⟨-1,-1⟩⟩,⟨⟨⟨2,2⟩,⟨0,-2⟩,⟨-1,0⟩⟩,⟨1,0⟩,⟨⟨2,2⟩,⟨0,-2⟩,⟨-1,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-1,1⟩,⟨0,1⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨-1,1⟩,⟨0,1⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨8,8⟩,⟨5,7⟩,⟨3,6⟩⟩,⟨-1,0⟩,⟨⟨8,8⟩,⟨5,7⟩,⟨3,6⟩⟩,⟨0,0⟩⟩,⟨⟨⟨21,29⟩,⟨14,-22⟩,⟨-19,-6⟩⟩,⟨1,4⟩,⟨⟨21,29⟩,⟨14,-22⟩,⟨-19,-6⟩⟩,⟨1,1⟩⟩,⟨⟨⟨13,8⟩,⟨5,3⟩,⟨0,6⟩⟩,⟨1,4⟩,⟨⟨13,8⟩,⟨5,3⟩,⟨0,6⟩⟩,⟨1,2⟩⟩,⟨⟨⟨2,-5⟩,⟨-4,0⟩,⟨1,3⟩⟩,⟨0,-1⟩,⟨⟨2,-5⟩,⟨-4,0⟩,⟨1,3⟩⟩,⟨0,0⟩⟩,⟨⟨⟨0,-2⟩,⟨-2,-2⟩,⟨-1,0⟩⟩,⟨1,0⟩,⟨⟨0,-2⟩,⟨-2,-2⟩,⟨-1,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨25,13⟩,⟨-20,9⟩,⟨4,-16⟩⟩,⟨1,0⟩,⟨⟨25,13⟩,⟨-20,9⟩,⟨4,-16⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-8,16⟩,⟨-3,-7⟩,⟨7,6⟩⟩,⟨-1,0⟩,⟨⟨-8,16⟩,⟨-3,-7⟩,⟨7,6⟩⟩,⟨0,0⟩⟩,⟨⟨⟨16,93⟩,⟨59,-41⟩,⟨-44,-32⟩⟩,⟨6,1⟩,⟨⟨16,93⟩,⟨59,-41⟩,⟨-44,-32⟩⟩,⟨-1,1⟩⟩,⟨⟨⟨-2,12⟩,⟨9,-2⟩,⟨-4,-6⟩⟩,⟨0,-1⟩,⟨⟨-2,12⟩,⟨9,-2⟩,⟨-4,-6⟩⟩,⟨0,0⟩⟩,⟨⟨⟨10,2⟩,⟨-6,5⟩,⟨0,-6⟩⟩,⟨-1,0⟩,⟨⟨10,2⟩,⟨-6,5⟩,⟨0,-6⟩⟩,⟨0,0⟩⟩,⟨⟨⟨2,-4⟩,⟨2,4⟩,⟨-3,0⟩⟩,⟨-1,0⟩,⟨⟨2,-4⟩,⟨2,4⟩,⟨-3,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-13,-4⟩,⟨-6,-4⟩,⟨-6,-2⟩⟩,⟨-1,0⟩,⟨⟨-13,-4⟩,⟨-6,-4⟩,⟨-6,-2⟩⟩,⟨0,0⟩⟩,⟨⟨⟨32,6⟩,⟨-100,56⟩,⟨-66,-31⟩⟩,⟨14,-15⟩,⟨⟨32,6⟩,⟨-100,56⟩,⟨-66,-31⟩⟩,⟨9,-3⟩⟩,⟨⟨⟨2,28⟩,⟨19,-9⟩,⟨-12,-11⟩⟩,⟨0,1⟩,⟨⟨2,28⟩,⟨19,-9⟩,⟨-12,-11⟩⟩,⟨0,0⟩⟩,⟨⟨⟨0,-2⟩,⟨1,1⟩,⟨-1,0⟩⟩,⟨1,0⟩,⟨⟨0,-2⟩,⟨1,1⟩,⟨-1,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-1,0⟩,⟨-2,0⟩,⟨-1,-1⟩⟩,⟨-1,0⟩,⟨⟨-1,0⟩,⟨-2,0⟩,⟨-1,-1⟩⟩,⟨0,0⟩⟩,⟨⟨⟨29,24⟩,⟨41,23⟩,⟨21,5⟩⟩,⟨5,-6⟩,⟨⟨29,24⟩,⟨41,23⟩,⟨21,5⟩⟩,⟨1,0⟩⟩,⟨⟨⟨14,24⟩,⟨-21,-2⟩,⟨11,-9⟩⟩,⟨-4,1⟩,⟨⟨14,24⟩,⟨-21,-2⟩,⟨11,-9⟩⟩,⟨1,0⟩⟩,⟨⟨⟨-3,1⟩,⟨2,-3⟩,⟨0,2⟩⟩,⟨-1,0⟩,⟨⟨-3,1⟩,⟨2,-3⟩,⟨0,2⟩⟩,⟨0,0⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma pre0 : ∀ i, prepared (1 : Cb (⟨2,-1⟩:G) ⟨1,0⟩) ⟨32,24⟩ ⟨847904768,-346292224⟩ (picked vs0 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma inject0 : ∀ i j, Arrives (picked vs0 i).w (picked vs0 j) → i=j := by
  apply injectTags _ (⟨32,6,36⟩ : Place 41) (⟨10,99,4⟩ : Place 101) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma loc0 : ∀ i : Fin 25, (test left ⟨32,24⟩ ⟨847904768,-346292224⟩ (picked vs0 i).w && test right ⟨32,24⟩ ⟨847904768,-346292224⟩ (picked vs0 i).w) = true → i.val ∈ [0] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma cut0 : Reject ⟨32,24⟩ ⟨847904768,-346292224⟩ (3*(picked vs0 0).t) (picked vs0 0).w := by
  apply rejectLarge _ _ _ ⟨847904768,-346292224⟩ ⟨408420352,31064064⟩ _ ⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩ 1384
  case ho => exact fixLost ((⟨1,-1⟩:G)^34*(⟨2,-1⟩:G)^11) ((⟨1,-1⟩:G)^34*(⟨2,-1⟩:G)^10) (by decide) (by decide) (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^34) (divCert (by decide)) (divCert (by decide)) _ _)) (lost5 (p:=⟨2,-1⟩) (q:=⟨2,1⟩) (fromPrime (by decide)) (by decide) (cpCert ⟨-1,0⟩ (by decide)) (fun X _ _ => Or.inr (divCert (by decide))) 10) (cpCert ⟨-1643,1757⟩ (by decide)))
  case cut => exact (scalarRule _ _ (by decide))
  case hb => exact cpCert ⟨1,0⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma deny0 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨2,-1⟩:G) ⟨1,0⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (1 : Cb (⟨2,-1⟩:G) ⟨1,0⟩) ⟨32,24⟩ ⟨847904768,-346292224⟩ := by
  apply noExit φ S _ _ _ vs0 [0] inject0 pre0 loc0
  intro i hi
  simp at hi
  · obtain rfl : i = 0 := by omega
    exact cut0
end F57

set_option maxRecDepth 18000 in
set_option maxHeartbeats 12000000 in
def L57 : Deck := (387027084024048584062321707328295636906548957195837220485257495242286927148044232923613677194309134182848193873227450327716332219308722618368,8)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 12000 in
lemma rows57n0 : Steps ⟨2,-1⟩ ⟨1,0⟩ L57 3 9 :=
  checked [141289383297408,140189888446337,141289400140159,141293678329729,141289416786047,140189888446849] (by decide +kernel)
lemma steps57 : Steps ⟨2,-1⟩ ⟨1,0⟩ L57 3 (L57.2+1) := rows57n0
set_option maxRecDepth 30000 in
set_option maxHeartbeats 200000000 in
lemma rank57 : matrixOK ⟨2,-1⟩ ⟨1,0⟩ L57 (0, 1) (0, 2) := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
def idx57 : List ℕ := [3,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 200000000 in
lemma visited57 : visit ⟨2,-1⟩ ⟨1,0⟩ L57 pool idx57 := by decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 10000000 in
lemma field57 (sq : Squarefree ((⟨2,-1⟩:G)*⟨1,0⟩)) : Short ⟨2,-1⟩ ⟨1,0⟩ := by
  apply checkedClass _ _ ⟨-1,1⟩ L57 idx57 (0, 1) (0, 2) sq (by unfold multiple;decide)
    (by decide) (by decide) rank57 steps57 visited57
  left; decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma done57 : ¬ bad ⟨32,24⟩ := by
  have he : Squarefree (⟨2,-1⟩:G) := (sfPrime (by decide))
  have hf : Squarefree (⟨1,0⟩:G) := (by exact IsUnit.squarefree (Zsqrtd.norm_eq_one_iff.mp (by decide)))
  have hp : IsCoprime (⟨2,-1⟩:G) ⟨1,0⟩ := (cp (by decide))
  have hh := field57 (squarefree_mul_iff.mpr ⟨hp.isRelPrime,he,hf⟩)
  obtain ⟨K,_,_,φ,S⟩ := construct (by decide) he hf hp
    (lower hh (mul_ne_zero he.ne_zero hf.ne_zero))
  apply splitCase (e:=⟨2,-1⟩) (f:=⟨1,0⟩) _ ⟨-8,4⟩ ⟨2,0⟩ (by decide) (by decide)
    (by unfold multiple;decide)
  · exact F57.deny0 φ S
  · right;left;unfold multiple;decide

end Cb
end SF
