import Mathlib

open Finset

private lemma extendMap {ι : Type} [DecidableEq ι] {R : Finset ι} {x : ι}
    {f g : ι → ι} (h : Set.InjOn f R) (e : ∀ i ∈ R, g i = f i)
    (fresh : ∀ i ∈ R, g x ≠ f i) : Set.InjOn g ↑(insert x R) := by
  intro i hi' j hj' he
  rcases mem_insert.mp hi' with rfl|hi <;> rcases mem_insert.mp hj' with rfl|hj
  · rfl
  · exact (fresh _ hj (he.trans (e _ hj))).elim
  · exact (fresh _ hi (he.symm.trans (e _ hi))).elim
  · exact h hi hj ((e _ hi).symm.trans (he.trans (e _ hj)))

/-- Distinct representatives and distinct symbols need only row injectivity. -/
private lemma chooseDistinct {ι : Type} [Fintype ι] [DecidableEq ι]
    (X : ι → ι → ι) (h : ∀ i, Function.Injective (X i)) (R F S : Finset ι)
    (size : F.card + S.card + 2*R.card ≤ Fintype.card ι + 1) :
    ∃ f : ι → ι, Set.InjOn f R ∧ Set.InjOn (fun i => X i (f i)) R ∧
      ∀ i ∈ R, f i ∉ F ∧ X i (f i) ∉ S := by
  induction R using Finset.induction_on with
  | empty => exact ⟨id, by simp, by simp⟩
  | @insert x R hx ih =>
    rw [card_insert_of_notMem hx] at size
    obtain ⟨f,hf,hg,avoid⟩ := ih (by omega)
    let A := (F ∪ R.image f).image (X x)
    let B := S ∪ R.image (fun i => X i (f i))
    have miss : ¬ univ.image (X x) ⊆ A ∪ B := by
      intro hsub
      have c := (card_le_card hsub).trans (card_union_le A B)
      rw [card_image_of_injective _ (h x),card_univ] at c
      have a : A.card ≤ F.card + R.card := card_image_le.trans ((card_union_le _ _).trans
        (Nat.add_le_add_left card_image_le _))
      have b : B.card ≤ S.card + R.card := (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
      omega
    obtain ⟨y,hy,hn⟩ := not_subset.mp miss
    obtain ⟨c,_,rfl⟩ := mem_image.mp hy
    let g := Function.update f x c
    have eq (i) (hi : i ∈ R) : g i = f i := Function.update_of_ne
      (show i ≠ x from fun e => hx (e ▸ hi)) _ _
    have atx : g x = c := Function.update_self _ _ _
    have free : c ∉ F ∪ R.image f := fun he => hn (mem_union_left _ (mem_image_of_mem _ he))
    have ok : X x c ∉ B := fun he => hn (mem_union_right _ he)
    refine ⟨g,extendMap hf eq ?_,extendMap hg (fun i hi => congrArg _ (eq i hi)) ?_,?_⟩
    · intro i hi e
      exact free (mem_union_right _ (mem_image.mpr ⟨i,hi,e.symm.trans atx⟩))
    · intro i hi e
      rw [atx] at e
      exact ok (mem_union_right _ (mem_image.mpr ⟨i,hi,e.symm⟩))
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · rw [atx]
        exact ⟨fun m => free (mem_union_left _ m),fun m => ok (mem_union_left _ m)⟩
      · rw [eq i hi]
        exact avoid _ hi

theorem Conjectures.MolsTen.LatinPartialTransversalAvoidance : (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (X : ι → ι → ι) (R F S : Finset ι), (∀ r c₁ c₂ : ι, X r c₁ = X r c₂ → c₁ = c₂) → (∀ r₁ r₂ c : ι, X r₁ c = X r₂ c → r₁ = r₂) → F.card + S.card + 2 * R.card ≤ Fintype.card ι + 1 → ∃ f : ι → ι, (∀ r₁ ∈ R, ∀ r₂ ∈ R, f r₁ = f r₂ → r₁ = r₂) ∧ (∀ r₁ ∈ R, ∀ r₂ ∈ R, X r₁ (f r₁) = X r₂ (f r₂) → r₁ = r₂) ∧ (∀ r ∈ R, f r ∉ F ∧ X r (f r) ∉ S)) := by
  intro ι _ _ X R F S h _ size
  obtain ⟨f,hf,hg,avoid⟩ := chooseDistinct X (fun i _ _ => h i _ _) R F S size
  exact ⟨f,fun _ hi _ hj => hf hi hj,fun _ hi _ hj => hg hi hj,avoid⟩
