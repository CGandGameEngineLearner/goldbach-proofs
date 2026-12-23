import Conjectures.CenterManuscripts.TreeDiameterRatio.Cut
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Option

/- Mathematics from Ziyu Neroli, The parity of the diameter of unlabelled trees, Dec 2026. -/

open SimpleGraph Sum

namespace TreeRatio
noncomputable section

variable {V W X : Type} {G : SimpleGraph V} {H : SimpleGraph W} {T : SimpleGraph X}

def glue (G : SimpleGraph V) (H : SimpleGraph W) (a : V) (b : W) :
    SimpleGraph (V ⊕ W) where
  Adj x y := match x, y with
    | inl u, inl v => G.Adj u v
    | inr u, inr v => H.Adj u v
    | inl u, inr v => u = a ∧ v = b
    | inr v, inl u => u = a ∧ v = b
  symm := by
    constructor
    rintro (x|x) (y|y) h
    · exact Adj.symm (G := G) h
    · exact h
    · exact h
    · exact Adj.symm (G := H) h
  loopless := by
    constructor
    rintro (x|x)
    · exact G.loopless.irrefl _
    · exact H.loopless.irrefl _

theorem link (G : SimpleGraph V) (H : SimpleGraph W) (a : V) (b : W) :
    (glue G H a b).Adj (inl a) (inr b) := ⟨rfl, rfl⟩

theorem stay {u v : X} (ht : T.IsTree) (e : T.Adj u v)
    (f : G →g T) (a : V) (ha : f a = u) (hne : ∀ x, f x ≠ v)
    (hc : G.Connected) (x : V) : f x ∈ half T u v := by
  have h := (G.reachable_iff_reflTransGen a x).mp (hc a x)
  induction h with
  | refl => rw [ha]; exact (pole e).property
  | @tail y z _ h ih =>
    rcases side ht e (f z) with hz | hz
    · have := (cross_adj ht e ⟨_, ih⟩ ⟨_, hz⟩).mp (f.map_adj h)
      exact (hne z this.2).elim
    · exact hz

variable [Finite V] [Finite W] [Finite X]

theorem glue_tree (ht : G.IsTree) (hu : H.IsTree) (a : V) (b : W) :
    (glue G H a b).IsTree := by
  let J := glue G H a b
  let l : G →g J := ⟨inl, fun h => h⟩
  let r : H →g J := ⟨inr, fun h => h⟩
  have e := link G H a b
  have hc : J.Connected := by
    apply J.connected_iff_exists_forall_reachable.mpr
    refine ⟨inl a, ?_⟩
    rintro (x|y)
    · exact (ht.connected a x).map l
    · exact e.reachable.trans ((hu.connected b y).map r)
  let f : Option (G.edgeSet ⊕ H.edgeSet) → J.edgeSet
    | none => ⟨s(inl a, inr b), e⟩
    | some (inl x) => l.mapEdgeSet x
    | some (inr y) => r.mapEdgeSet y
  have onto : Function.Surjective f := by
    rintro ⟨p, hp⟩
    induction p using Sym2.inductionOn with
    | hf x y =>
      cases x with
      | inl x =>
        cases y with
        | inl y => exact ⟨some (inl ⟨s(x,y), hp⟩), rfl⟩
        | inr y =>
          change x = a ∧ y = b at hp
          obtain ⟨rfl,rfl⟩ := hp
          exact ⟨none, rfl⟩
      | inr x =>
        cases y with
        | inl y =>
          change y = a ∧ x = b at hp
          obtain ⟨rfl,rfl⟩ := hp
          exact ⟨none, Subtype.ext (Sym2.eq_swap ..)⟩
        | inr y => exact ⟨some (inr ⟨s(x,y), hp⟩), rfl⟩
  have h := Nat.card_le_card_of_surjective f onto
  rw [Finite.card_option, Nat.card_sum] at h
  have hg := (isTree_iff_connected_and_card.mp ht).2
  have hh := (isTree_iff_connected_and_card.mp hu).2
  apply isTree_iff_connected_and_card.mpr
  refine ⟨hc, le_antisymm ?_ hc.card_vert_le_card_edgeSet_add_one⟩
  change Nat.card J.edgeSet + 1 ≤ _
  rw [Nat.card_sum]
  omega

omit [Finite W] in
theorem branch_image (ht : T.IsTree) {u v : X} (e : T.Adj u v) (hg : G.IsTree)
    (a : V) (f : G ↪g T) (ha : f a = u) (hne : ∀ x, f x ≠ v)
    (hs : ∀ y ∈ half T u v, ∃ x, f x = y) :
    branch ht e = encode hg a := by
  let g : V → half T u v := fun x =>
    ⟨f x, stay ht e f.toRelHom a ha hne hg.connected x⟩
  have h : Function.Bijective g := by
    constructor
    · exact fun _ _ he => f.injective (congrArg Subtype.val he)
    · intro y
      obtain ⟨x,hx⟩ := hs y y.property
      exact ⟨x, Subtype.ext hx⟩
  symm
  refine encode_eq.mpr ⟨⟨Equiv.ofBijective g h, ?_⟩, Subtype.ext ha⟩
  exact fun {x y} => f.map_adj_iff

theorem joins (hg : G.IsTree) (hh : H.IsTree) (a : V) (b : W) :
    branch (glue_tree hg hh a b) (link G H a b) = encode hg a ∧
    branch (glue_tree hg hh a b) (link G H a b).symm = encode hh b := by
  let J := glue G H a b
  let l : G ↪g J := ⟨⟨inl, inl_injective⟩, Iff.rfl⟩
  let r : H ↪g J := ⟨⟨inr, inr_injective⟩, Iff.rfl⟩
  have ht := glue_tree hg hh a b
  have e := link G H a b
  have hl : ∀ x, inl x ∈ half J (inl a) (inr b) :=
    stay ht e l.toRelHom a rfl (by intro x; exact inl_ne_inr) hg.connected
  have hr : ∀ y, inr y ∈ half J (inr b) (inl a) :=
    stay ht e.symm r.toRelHom b rfl (by intro y; exact inr_ne_inl) hh.connected
  constructor
  · apply branch_image ht e hg a l rfl (fun _ => inl_ne_inr)
    rintro (x|y) h
    · exact ⟨x,rfl⟩
    · have h' := hr y
      change J.dist (inr b) (inr y) = J.dist (inl a) (inr y) + 1 at h
      change J.dist (inl a) (inr y) = J.dist (inr b) (inr y) + 1 at h'
      omega
  · apply branch_image ht e.symm hh b r rfl (fun _ => inr_ne_inl)
    rintro (x|y) h
    · have h' := hl x
      change J.dist (inl a) (inl x) = J.dist (inr b) (inl x) + 1 at h
      change J.dist (inr b) (inl x) = J.dist (inl a) (inl x) + 1 at h'
      omega
    · exact ⟨y,rfl⟩

end
end TreeRatio
