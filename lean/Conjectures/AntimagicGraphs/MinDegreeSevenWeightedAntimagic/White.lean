import Conjectures.AntimagicGraphs.MinDegreeSevenWeightedAntimagic.Demands
namespace WAM
open Finset
open scoped Classical
noncomputable section
/- Choose one vertex from each specified class so that no two choices
belong to the same pair of possible roots. One class may be a singleton. -/
theorem distinct_keys {X : Type} [DecidableEq X] (key : X → Finset X)
    (hk : ∀ x, (key x).card ≤ 2) (hx : ∀ x, x ∈ key x)
    (D : Finset (Finset X)) (S : Finset X)
    (hc : ∀ T ∈ D, 2 ≤ T.card ∨ (T = S ∧ 1 ≤ T.card))
    (hd : ∀ T ∈ D, ∀ U ∈ D, ∀ x ∈ T, x ∈ U → T = U) :
    ∃ W : Finset X, Set.InjOn key ↑W ∧ ∀ T ∈ D, ∃ x ∈ W, x ∈ T := by
  let cand : D → Finset (Finset X) := fun T => T.val.image key
  have hh : ∀ I : Finset D, I.card ≤ (I.biUnion cand).card := by
    intro I
    let L := I.biUnion Subtype.val
    let K := I.biUnion cand
    have hcL : 2 * I.card ≤ L.card + 1 := by
      have hdis : (I : Set D).PairwiseDisjoint (Subtype.val : D → Finset X) := by
        intro T _ U _ hne
        exact disjoint_left.mpr fun x ht hu =>
          hne (Subtype.ext (hd _ T.property _ U.property x ht hu))
      have hsum : ∑ T ∈ I, (if (T:Finset X) = S then 1 else 0) ≤ (1:ℕ) := by
        rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
        exact card_le_one.mpr fun T ht U hu => Subtype.ext
          ((mem_filter.mp ht).2.trans (mem_filter.mp hu).2.symm)
      have hle : ∑ _T ∈ I, (2:ℕ) ≤ ∑ T ∈ I, (T.val.card + if T.val = S then 1 else 0) := by
        refine sum_le_sum fun T _ => ?_
        rcases hc T T.property with h|⟨h,hc'⟩
        · omega
        · rw [if_pos h];omega
      rw [sum_const,smul_eq_mul,sum_add_distrib,← card_biUnion hdis] at hle
      dsimp only [L]
      omega
    have hLK : L ⊆ K.biUnion id := by
      intro x hxL
      obtain ⟨T,hT,hxt⟩ := mem_biUnion.mp hxL
      exact mem_biUnion.mpr ⟨key x,mem_biUnion.mpr ⟨T,hT,mem_image_of_mem key hxt⟩,hx x⟩
    have hk' : L.card ≤ K.card * 2 := by
      refine (card_le_card hLK).trans (card_biUnion_le_card_mul _ _ _ ?_)
      intro B hB
      obtain ⟨T,_,ht⟩ := mem_biUnion.mp hB
      obtain ⟨x,_,rfl⟩ := mem_image.mp ht
      exact hk x
    change I.card ≤ K.card
    omega
  obtain ⟨m,hm,hmem⟩ := (all_card_le_biUnion_card_iff_exists_injective cand).mp hh
  choose f hf he using fun T => mem_image.mp (show m T ∈ T.val.image key from hmem T)
  refine ⟨univ.image f,?_,?_⟩
  · intro x hx' y hy heq
    obtain ⟨T,_,rfl⟩ := mem_image.mp hx'
    obtain ⟨U,_,rfl⟩ := mem_image.mp hy
    exact congrArg f (hm ((he T).symm.trans (heq.trans (he U))))
  · intro T hT
    exact ⟨f ⟨T,hT⟩,mem_image_of_mem _ (mem_univ _),hf _⟩
end

namespace CutWitness.Reserved
variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {C : CutWitness G} {p : Option C.X}
  (R : C.Reserved p)

def Covers (W : Finset C.X) (r : C.X) : Prop :=
  ∀ x : C.X, 0 < R.ctrl.deg x →
    (x = r ∨ ∃ z : C.X, z ≠ x ∧ R.Same x z ∧ 0 < R.ctrl.deg z) →
    ∃ y ∈ W, 0 < R.ctrl.deg y ∧ R.Same x y

theorem choose_white (r : C.X) :
    ∃ W : Finset C.X, Set.InjOn R.ctrl.key ↑W ∧ R.Covers W r := by
  let f := fun x : C.X => univ.filter (fun y : C.X => 0 < R.ctrl.deg y ∧ R.Same x y)
  let D := (univ.image f).filter fun S => 2 ≤ S.card ∨ (S = f r ∧ 1 ≤ S.card)
  have hd : ∀ T ∈ D, ∀ U ∈ D, ∀ x ∈ T, x ∈ U → T = U := by
    intro T ht U hu x hxt hxu
    obtain ⟨v,_,rfl⟩ := mem_image.mp (mem_filter.mp ht).1
    obtain ⟨w,_,rfl⟩ := mem_image.mp (mem_filter.mp hu).1
    have hv := (mem_filter.mp hxt).2.2
    have hw := (mem_filter.mp hxu).2.2
    ext y
    simp only [f,mem_filter,mem_univ,true_and]
    exact and_congr_right' ⟨fun hy h c hc => (hw h c hc).trans
      ((hv h c hc).symm.trans (hy h c hc)),fun hy h c hc => (hv h c hc).trans
      ((hw h c hc).symm.trans (hy h c hc))⟩
  obtain ⟨W,hk,hW⟩ := distinct_keys R.ctrl.key R.ctrl.key_card R.ctrl.key_contains D (f r)
    (fun _ h => (mem_filter.mp h).2) hd
  refine ⟨W,hk,?_⟩
  intro x hx hother
  have hxx : x ∈ f x := mem_filter.mpr ⟨mem_univ _,hx,fun _ _ _ => rfl⟩
  have hmem : f x ∈ D := by
    refine mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ x),?_⟩
    rcases hother with rfl|⟨z,hz,hs,hpos⟩
    · exact .inr ⟨rfl,card_pos.mpr ⟨_,hxx⟩⟩
    · have hz' : z ∈ f x := mem_filter.mpr ⟨mem_univ _,hpos,hs⟩
      have hh := card_le_card (show {z,x} ⊆ f x from insert_subset hz' (singleton_subset_iff.mpr hxx))
      rw [card_pair hz] at hh
      exact .inl hh
  obtain ⟨y,hy,hy'⟩ := hW _ hmem
  exact ⟨y,hy,(mem_filter.mp hy').2⟩

end CutWitness.Reserved
end WAM
