import Homogeneous148
namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Operator
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}


variable {F : Type} [Field F] {n r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)


open scoped ComplexOrder
namespace CompactLie

theorem homogeneous.root {w X} (h : homogeneous D w X) (hn : X ≠ 0) (hw : w ≠ 0) :
    w ∈ rootWeights D := by
  by_cases e : X.1 = 0
  · have k : X.2ᴴ ≠ 0 := by
      intro f
      exact hn (Prod.ext e (by simpa using congrArg Matrix.conjTranspose f))
    have a : -w ∈ rootWeights D :=
      ⟨_,nonzero_weight_root h.2.1 k _ (neg_ne_zero.mpr hw) h.2.2⟩
    simpa using root_negative a
  exact ⟨_,nonzero_weight_root h.1.1 e _ hw h.1.2⟩

theorem word_height {H : Weight r →+ ℤ} (hh : PositiveHeight D H)
    {w X} (h : Word C w X) : 0 < H w := by
  induction h with
  | single i => exact hh _ i.property.1
  | more i _ _ ih => rw [map_add]; exact add_pos (hh _ i.property.1) ih

theorem word_borel {w X} (h : Word C w X) (hn : X ≠ 0) : BorelWeight D w := by
  obtain ⟨H,hh⟩ := community_height D
  have hp := word_height C hh h
  have hw : w ≠ 0 := by intro e;rw [e,map_zero] at hp;omega
  rcases borel_signs D w ((word_weight C h).root hn hw) with k|k
  · exact k
  have a := hh _ k
  rw [map_neg] at a
  omega

theorem word_simple {w X} (h : Word C w X) (i : SimpleIndex D) (he : w = i.val) :
    X = up C i := by
  cases h with
  | single j => rw [show j = i from Subtype.ext he]
  | more j k hn => exact (i.property.2 ⟨_,_,j.property.1,word_borel C k hn,by rw [he]⟩).elim

#print axioms word_simple
#print axioms word_borel
