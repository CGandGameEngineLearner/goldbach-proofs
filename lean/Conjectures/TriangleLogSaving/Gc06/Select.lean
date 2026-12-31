import Conjectures.TriangleLogSaving.Gc06.Scene

open Finset
open scoped Classical
noncomputable section
namespace TileC

private def separated (K X : Finset ℤ) :=
  ∀ x ∈ X, ∀ d ∈ K, ∀ y ∈ X, ∀ b ∈ K, x+d=y+b → x=y

private def forbid (K : Finset ℤ) :=
  insert 0 ((K ×ˢ K).image fun p => p.1-p.2)

private lemma growSites (K X Y : Finset ℤ) (hx : separated K X) (n : ℕ)
    (hs : (X.card+n)*(forbid K).card ≤ Y.card) :
    ∃ T ⊆ Y, T.card = n ∧ Disjoint T X ∧ separated K (T ∪ X) := by
  induction n with
  | zero => exact ⟨∅,empty_subset _,rfl,disjoint_empty_left _,by simpa using hx⟩
  | succ n ih =>
    obtain ⟨T,hT,ht,hd,he⟩ := ih
      ((Nat.mul_le_mul_right _ (show X.card+n ≤ X.card+n.succ by omega)).trans hs)
    let R := T ∪ X
    let B := (R ×ˢ forbid K).image fun p => p.1+p.2
    have hc : B.card < Y.card := by
      refine lt_of_le_of_lt card_image_le ?_
      rw [card_product,show R.card = X.card+n by unfold R; rw [card_union_of_disjoint hd,ht,add_comm]]
      have hp : 0 < (forbid K).card := card_pos.mpr ⟨0,mem_insert_self ..⟩
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by omega) hp) hs
    obtain ⟨a,ha,hb⟩ := exists_mem_notMem_of_card_lt_card hc
    have hn : a ∉ R := fun h => hb (mem_image.mpr
      ⟨(a,0),mem_product.mpr ⟨h,mem_insert_self ..⟩,add_zero _⟩)
    have ne (x : ℤ) (h : x ∈ R) (b : ℤ) (h₁ : b ∈ K) (d : ℤ) (h₂ : d ∈ K) :
        a+d ≠ x+b := by
      intro e
      refine hb (mem_image.mpr ⟨(x,b-d),mem_product.mpr ⟨h,mem_insert_of_mem
        (mem_image.mpr ⟨(b,d),mem_product.mpr ⟨h₁,h₂⟩,rfl⟩)⟩,?_⟩)
      change x+(b-d) = a
      omega
    refine ⟨insert a T,insert_subset ha hT,?_,?_,?_⟩
    · rw [card_insert_of_notMem (fun h => hn (mem_union_left _ h)),ht]
    · exact disjoint_insert_left.mpr ⟨fun h => hn (mem_union_right _ h),hd⟩
    rw [insert_union]
    intro x hx' d hd' y hy b hb' e
    rcases mem_insert.mp hx' with rfl|hxx <;> rcases mem_insert.mp hy with rfl|hy
    · rfl
    · exact (ne y hy b hb' d hd' e).elim
    · exact (ne x hxx d hd' b hb' e.symm).elim
    · exact he x hxx d hd' y hy b hb' e

private lemma splitSites (k m : ℕ) (T F : Finset ℤ) (ht : T.card = 2*(k+3))
    (hf : F.card = 2*m) :
    ∃ (A : Finset ℤ) (t : Job k → ℤ), A ⊆ F ∧ A.card = m ∧
      (∀ i, t i ∈ T) ∧ Function.Injective t ∧
      ((∀ x ∈ A, ∀ i, t i < x) ∨ (∀ x ∈ A, ∀ i, x < t i)) := by
  let e := Fintype.equivFinOfCardEq (show Fintype.card (Job k) = k+3 by simp [Job])
  let f := T.orderEmbOfFin ht
  let j : Fin (2*(k+3)) := ⟨k+2,by omega⟩
  let y := f j
  have h := card_filter_add_card_filter_not (s := F) (fun x => y < x)
  by_cases h₁ : m ≤ (F.filter fun x => y < x).card
  · obtain ⟨A,ha,ca⟩ := exists_subset_card_eq h₁
    let u (i : Job k) : Fin (2*(k+3)) := ⟨(e i).val,by omega⟩
    refine ⟨A,fun i => f (u i),ha.trans (filter_subset _ _),ca,
      fun i => T.orderEmbOfFin_mem ht _,?_,Or.inl ?_⟩
    · exact f.injective.comp (fun a b he => e.injective (Fin.ext (congrArg (@Fin.val (2*(k+3))) he)))
    intro x hx i
    exact lt_of_le_of_lt (f.monotone (show u i ≤ j by simp [u,j]; omega))
      (mem_filter.mp (ha hx)).2
  · obtain ⟨A,ha,ca⟩ := exists_subset_card_eq
      (show m ≤ (F.filter fun x => ¬ y < x).card by omega)
    let u (i : Job k) : Fin (2*(k+3)) := ⟨k+3+(e i).val,by omega⟩
    refine ⟨A,fun i => f (u i),ha.trans (filter_subset _ _),ca,
      fun i => T.orderEmbOfFin_mem ht _,?_,Or.inr ?_⟩
    · apply f.injective.comp
      intro a b he
      apply e.injective
      apply Fin.ext
      simpa [u] using congrArg Fin.val he
    intro x hx i
    apply lt_of_le_of_lt (le_of_not_gt (mem_filter.mp (ha hx)).2)
    exact f.strictMono (show j < u i by simp [j,u]; omega)

theorem selectSites (k L : ℕ) :
    ∃ B : ℕ, 0 < B ∧ ∀ (m : ℕ), B ≤ m →
    ∀ (K M F Y W : Finset ℤ), K.card ≤ L →
      B*m ≤ M.card → B*m ≤ F.card → B ≤ Y.card → W.Nonempty →
    ∃ (U A : Finset ℤ) (a : ℤ) (t : Job k → ℤ),
      U ⊆ M ∧ A ⊆ F ∧ a ∈ W ∧ (∀ i, t i ∈ Y) ∧ U.card = 10*m ∧ A.card = m ∧
      Disjoint U A ∧ Function.Injective t ∧
      a ∉ U ∪ A ∧ a ∉ univ.image t ∧ Disjoint (U ∪ A) (univ.image t) ∧
      ((∀ x ∈ A, ∀ i, t i < x) ∨ (∀ x ∈ A, ∀ i, x < t i)) ∧
      let X := insert a ((U ∪ A) ∪ univ.image t)
      ∀ x ∈ X, ∀ d ∈ K, ∀ y ∈ X, ∀ b ∈ K, x+d=y+b → x=y := by
  let B := (2*(k+3)+14)*(L*L+1)
  have bp : 0 < B := by unfold B; positivity
  refine ⟨B,bp,?_⟩
  intro m hm K M F Y W hK hM hF hY hW
  obtain ⟨a,ha⟩ := hW
  have hc : (forbid K).card ≤ L*L+1 := by
    refine (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans ?_) 1)
    rw [card_product]
    exact Nat.mul_le_mul hK hK
  have hs : separated K {a} := by
    intro x hx d _ y hy _ _ _
    exact (mem_singleton.mp hx).trans (mem_singleton.mp hy).symm
  obtain ⟨T,ht,ct,dt,st⟩ := growSites K {a} Y hs (2*(k+3))
    ((Nat.mul_le_mul (by rw [card_singleton]; omega) hc).trans hY)
  have hmax : (1 + 2*(k+3) + 12*m)*(forbid K).card ≤ B*m := by
    unfold B
    rw [mul_right_comm]
    apply Nat.mul_le_mul _ hc
    have h := Nat.le_mul_of_pos_right (2*(k+3)) (bp.trans_le hm)
    rw [add_mul]
    omega
  have hta := card_union_le T {a}
  rw [card_singleton] at hta
  obtain ⟨D,hd,cd,dd,sd⟩ := growSites K (T ∪ {a}) F st (2*m)
    ((Nat.mul_le_mul_right _ (by omega)).trans (hmax.trans hF))
  have hdt := card_union_le D (T ∪ {a})
  obtain ⟨U,hu,cu,du,su⟩ := growSites K (D ∪ (T ∪ {a})) M sd (10*m)
    ((Nat.mul_le_mul_right _ (by omega)).trans (hmax.trans hM))
  obtain ⟨A,t,hA,cA,htT,hi,ho⟩ := splitSites k m T D ct cd
  have ht' : univ.image t ⊆ T := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact htT i
  rw [disjoint_union_right, disjoint_union_right, disjoint_singleton_right] at du
  rw [disjoint_union_right, disjoint_singleton_right] at dd
  rw [disjoint_singleton_right] at dt
  refine ⟨U,A,a,t,hu,hA.trans hd,ha,fun i => ht (htT i),cu,cA,du.1.mono_right hA,hi,
    fun h => (mem_union.mp h).elim du.2.2 (fun e => dd.2 (hA e)),fun h => dt (ht' h),
    disjoint_union_left.mpr ⟨du.2.1.mono_right ht',(dd.1.mono_left hA).mono_right ht'⟩,ho,?_⟩
  have hsub : insert a ((U ∪ A) ∪ univ.image t) ⊆ U ∪ (D ∪ (T ∪ {a})) := by
    intro x hx
    simp only [mem_insert,mem_union,mem_singleton] at hx ⊢
    rcases hx with rfl | ((h|h)|h)
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inl h
    · exact Or.inr (Or.inl (hA h))
    · exact Or.inr (Or.inr (Or.inl (ht' h)))
  exact fun x hx d hd y hy b hb => su x (hsub hx) d hd y (hsub hy) b hb

end TileC
