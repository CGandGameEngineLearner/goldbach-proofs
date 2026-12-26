import Conjectures.TriangleLogSaving.Os04.Finish

/- Adapted from Os04.Upper. Retain the eight forced colors and the
   unique index belonging to each color in the packing argument. -/
namespace F.OX
open Finset Entry Probe
open scoped Classical

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
def Slot (i : ℕ) : Prop :=
  color i ∈ keys ∧ (gMask i).testBit (color i) = true ∧
    (gMask i).testBit (alt (color i)) = true

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
instance (i : ℕ) : Decidable (Slot i) := by unfold Slot; infer_instance

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
def Off (J : Finset ℕ) := J.filter fun i => (gMask i &&& side) ≠ 0

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem distribution {J : Finset ℕ} (h : J.card = 10) (b : ∀ j ∈ J, j < 4777)
    (cover : ∀ i < needSize, ∃ j ∈ J, (gMask j).testBit i = true)
    (n : 2 ≤ (J.filter fun i => alive i = true).card) :
    (∀ i ∈ J, i ∈ Off J ∨ i ∈ ends) ∧
    (∀ i ∈ Off J, Slot i ∧ alive i = false) ∧
    Set.InjOn color ↑(Off J) := by
  let X := J.filter fun j => (gMask j &&& side) ≠ 0
  have xs : X ⊆ J := filter_subset _ _
  have hv (j : ℕ) (hj : j ∈ J) := List.all_eq_true.mp marks_ok j (List.mem_range.mpr (b j hj))
  unfold marks at hv
  have row (j : ℕ) (hj : j ∈ J) := of_decide_eq_true (hv j hj)
  have edge (j : ℕ) (hj : j ∈ X) := (row j (xs hj)).2.1 (mem_filter.mp hj).2
  have far (i : ℕ) (hi : core.testBit i = true) :
      ∃ j ∈ J \ X, (gMask j).testBit i = true := by
    obtain ⟨j,hj,hb⟩ := cover i (within (by decide) hi)
    exact ⟨j, mem_sdiff.mpr ⟨hj, fun hm => F.Entry.blocked (edge j hm).1 hi hb⟩, hb⟩
  have many : 2 ≤ (J \ X).card := by
    by_contra! he
    have he' := card_le_one.mp (show (J \ X).card ≤ 1 by omega)
    obtain ⟨j,hj,_⟩ := far 1 (by decide)
    apply (row j (mem_sdiff.mp hj).1).1
    apply covers
    intro i hi
    obtain ⟨t,ht,ht'⟩ := far i hi
    rwa [he' j hj t ht]
  have get (k : ℕ) (hk : k ∈ keys) :
      (∃ j ∈ X, color j = k ∧ (gMask j).testBit k = true) ∧
      (∃ j ∈ X, color j = k ∧ (gMask j).testBit (alt k) = true) := by
    have hs : ∀ t ∈ keys, side.testBit t = true ∧ side.testBit (alt t) = true := by decide
    obtain ⟨a,ha,pa⟩ := cover k (within (by decide) (hs k hk).1)
    obtain ⟨d,hd,pd⟩ := cover (alt k) (within (by decide) (hs k hk).2)
    have ax : a ∈ X := mem_filter.mpr ⟨ha, fun he => F.Entry.blocked he (hs k hk).1 pa⟩
    have dx : d ∈ X := mem_filter.mpr ⟨hd, fun he => F.Entry.blocked he (hs k hk).2 pd⟩
    exact ⟨⟨a,ax,((edge a ax).2 k hk).1 (Or.inl pa),pa⟩,
      ⟨d,dx,((edge d dx).2 k hk).1 (Or.inr pd),pd⟩⟩
  have sub : keys.toFinset ⊆ X.image color := by
    intro k hk
    obtain ⟨a,ha,pa,_⟩ := (get k (List.mem_toFinset.mp hk)).1
    exact mem_image.mpr ⟨a,ha,pa⟩
  have hh := card_sdiff_of_subset xs
  have hk : keys.toFinset.card = 8 := by decide
  have low := card_le_card sub
  have high : (X.image color).card ≤ X.card := card_image_le
  have eq := eq_of_subset_of_card_le sub (by omega)
  have inj : Set.InjOn color ↑X := card_image_iff.mp (by omega)
  have inert (j : ℕ) (hj : j ∈ X) : Slot j ∧ alive j = false := by
    have key : color j ∈ keys := List.mem_toFinset.mp (eq.symm ▸ mem_image_of_mem color hj)
    obtain ⟨⟨a,ha,ea,pa⟩,⟨d,hd,ed,pd⟩⟩ := get _ key
    have aeq : a = j := inj ha hj ea
    have deq : d = j := inj hd hj ed
    subst a
    subst d
    exact ⟨⟨key,pa,pd⟩,(((edge j hj).2 _ key).2 pa pd).1⟩
  refine ⟨?_,inert,inj⟩
  have subA : J.filter (fun i => alive i = true) ⊆ J \ X := by
    intro i hi
    obtain ⟨hv,hm⟩ := mem_filter.mp hi
    exact mem_sdiff.mpr ⟨hv,fun hx => Bool.noConfusion (hm.symm.trans (inert i hx).2)⟩
  have ea := eq_of_subset_of_card_le subA (by omega)
  have u := max_live h b cover
  have v := u.2 (le_antisymm u.1 n)
  have aux : ∀ Y ∈ choices, Y ⊆ ends.toFinset := by decide +kernel
  intro i hi
  by_cases hx : i ∈ X
  · exact Or.inl hx
  right
  exact List.mem_toFinset.mp (aux _ v (ea.symm ▸ mem_sdiff.mpr ⟨hi,hx⟩))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
def selection (i t : ℕ) := Request.check (extra i) (bad t)

end F.OX
