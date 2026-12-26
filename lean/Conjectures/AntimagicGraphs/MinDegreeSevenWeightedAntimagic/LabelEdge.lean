import Conjectures.AntimagicGraphs.MinDegreeSevenWeightedAntimagic.LabelBase

/-! Every edge is either in H or occupies one of the three reserved roles
at exactly one leaf. -/
namespace WAM.CutWitness.Reserved

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {C : CutWitness G} {p : Option C.X}
  (R : C.Reserved p)

abbrev Roles := ↥R.H ⊕ ↥C.Y ⊕ ↥C.Y ⊕ ↥C.Y

def arm (C : CutWitness G) (d : C.Y → C.X) (y : C.Y) : Sym2 V := s((d y : V),(y : V))

lemma arm_ne_xy (C : CutWitness G) (x : C.X) (y : C.Y) : (x : V) ≠ (y : V) := by
  intro h
  exact Finset.disjoint_left.mp C.disjoint x.property (h.symm ▸ y.property)

lemma arm_eq (C : CutWitness G) (d d' : C.Y → C.X) (y z : C.Y) :
    arm C d y = arm C d' z ↔ d y = d' z ∧ y = z := by
  rw [arm, arm, Sym2.eq_iff]
  constructor
  · rintro (⟨h, he⟩ | ⟨h, _⟩)
    · exact ⟨Subtype.ext h, Subtype.ext he⟩
    · exact (arm_ne_xy C (d y) z h).elim
  · rintro ⟨h, he⟩
    exact Or.inl ⟨congrArg Subtype.val h, congrArg Subtype.val he⟩

lemma arm_inj (C : CutWitness G) (d : C.Y → C.X) : Function.Injective (arm C d) :=
  fun y z he => ((arm_eq C _ _ y z).mp he).2

lemma arm_ne (C : CutWitness G) {d d' : C.Y → C.X} (hne : ∀ y, d y ≠ d' y)
    (y z : C.Y) : arm C d y ≠ arm C d' z := by
  intro he
  obtain ⟨h, rfl⟩ := (arm_eq C _ _ y z).mp he
  exact hne y h

/-- The four classes are the residual, terminal, a-control and b-control edges. -/
def edgeOf : R.Roles → Sym2 V :=
  Sum.elim Subtype.val (Sum.elim (arm C R.f) (Sum.elim (arm C R.a) (arm C R.b)))

lemma edgeOf_injective : Function.Injective R.edgeOf := by
  have hf : ∀ y, arm C R.f y ∈ R.taken :=
    fun y => mem_union.mpr (.inl (mem_union.mpr (.inl (mem_image_of_mem _ (mem_univ y)))))
  have ha : ∀ y, arm C R.a y ∈ R.taken :=
    fun y => mem_union.mpr (.inl (mem_union.mpr (.inr (mem_image_of_mem _ (mem_univ y)))))
  have hb : ∀ y, arm C R.b y ∈ R.taken :=
    fun y => mem_union.mpr (.inr (mem_image_of_mem _ (mem_univ y)))
  unfold edgeOf
  apply Function.Injective.sumElim Subtype.val_injective
  · apply Function.Injective.sumElim (arm_inj C R.f)
    · exact (arm_inj C R.a).sumElim (arm_inj C R.b) (arm_ne C R.ab)
    · rintro y (z|z)
      · exact (arm_ne C R.af z y).symm
      · exact (arm_ne C R.bf z y).symm
  · intro e z he
    have hne := (mem_sdiff.mp e.property).2
    rw [he] at hne
    rcases z with y|y|y
    · exact hne (hf y)
    · exact hne (ha y)
    · exact hne (hb y)

lemma edgeOf_mem (i : R.Roles) : R.edgeOf i ∈ G.edgeFinset := by
  rcases i with e|y|y|y
  · exact (mem_sdiff.mp e.property).1
  · exact SimpleGraph.mem_edgeFinset.mpr (R.adjf y)
  · exact SimpleGraph.mem_edgeFinset.mpr (R.adja y)
  · exact SimpleGraph.mem_edgeFinset.mpr (R.adjb y)

lemma edgeOf_surj (e : Sym2 V) (he : e ∈ G.edgeFinset) : ∃ i, R.edgeOf i = e := by
  by_cases hh : e ∈ R.taken
  · simp only [taken, mem_union, mem_image] at hh
    rcases hh with (⟨y, _, rfl⟩|⟨y, _, rfl⟩)|⟨y, _, rfl⟩
    · exact ⟨.inr (.inl y), rfl⟩
    · exact ⟨.inr (.inr (.inl y)), rfl⟩
    · exact ⟨.inr (.inr (.inr y)), rfl⟩
  · exact ⟨.inl ⟨e, mem_sdiff.mpr ⟨he, hh⟩⟩, rfl⟩

lemma edgeOf_image : univ.image R.edgeOf = G.edgeFinset := by
  ext e
  rw [mem_image]
  constructor
  · rintro ⟨i, _, rfl⟩
    exact R.edgeOf_mem i
  · intro he
    obtain ⟨i, rfl⟩ := R.edgeOf_surj e he
    exact ⟨i, mem_univ i, rfl⟩

lemma edge_card : R.H.card + 3 * C.Y.card = G.edgeFinset.card := by
  rw [← R.edgeOf_image, card_image_of_injective _ R.edgeOf_injective, card_univ]
  simp only [Roles, Fintype.card_sum, Fintype.card_coe]
  omega

end WAM.CutWitness.Reserved
