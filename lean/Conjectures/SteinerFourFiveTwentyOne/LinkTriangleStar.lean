import Mathlib

theorem Conjectures.SteinerFourFiveTwentyOne.LinkTriangleStar : (by
    classical
    exact
      ∀ X : Finset (Fin 21), X.card = 16 → ∀ H R : Finset (Finset (Fin 21)), H ⊆ X.powersetCard 2 →
      R ⊆ X.powersetCard 3 → (∀ e ∈ X.powersetCard 2,
        (R.filter (fun T => e ⊆ T)).card = if e ∈ H then 0 else 1) →
      ∀ x ∈ X, (H.filter (fun e => x ∈ e)).card = 3 → (R.filter (fun T => x ∈ T)).card = 6) := by
  classical
  intro X hx H R hs hr h x hX hH
  let star := fun S : Finset (Fin 21) => (S.powersetCard 2).filter (fun e => x ∈ e)
  have sc (S : Finset (Fin 21)) (hm : x ∈ S) : (star S).card + 1 = S.card := by
    have eq : (star S).card = ((S.erase x).powersetCard 1).card := by
      symm
      refine Finset.card_bij (fun e _ => insert x e) ?_ ?_ ?_
      · intro e he
        obtain ⟨hsub,hc⟩ := Finset.mem_powersetCard.mp he
        have hn : x ∉ e := fun h => (Finset.mem_erase.mp (hsub h)).1 rfl
        exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.insert_subset hm (hsub.trans (Finset.erase_subset ..)),
            by rw [Finset.card_insert_of_notMem hn,hc]⟩,Finset.mem_insert_self ..⟩
      · intro e he f hf hh
        have hn : x ∉ e := fun h => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp he).1 h)).1 rfl
        have hn' : x ∉ f := fun h => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hf).1 h)).1 rfl
        simpa [hn,hn'] using congrArg (fun z : Finset (Fin 21) => z.erase x) hh
      intro e he
      obtain ⟨he,hxe⟩ := Finset.mem_filter.mp he
      obtain ⟨hes,hc⟩ := Finset.mem_powersetCard.mp he
      refine ⟨e.erase x,Finset.mem_powersetCard.mpr ⟨?_,?_⟩,Finset.insert_erase hxe⟩
      · exact fun y hy => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1,hes (Finset.mem_erase.mp hy).2⟩
      rw [Finset.card_erase_of_mem hxe,hc]
    rw [eq,Finset.card_powersetCard,Nat.choose_one_right,Finset.card_erase_add_one hm]
  let E := star X
  have hc : E.card + 1 = 16 := (sc _ hX).trans hx
  have he (T : Finset (Fin 21)) (ht : T ∈ R) :
      (E.filter fun e => e ⊆ T).card = if x ∈ T then 2 else 0 := by
    obtain ⟨htx,hct⟩ := Finset.mem_powersetCard.mp (hr ht)
    have heq : (E.filter fun e => e ⊆ T) = star T := by
      ext e
      simp only [E,star,Finset.mem_filter,Finset.mem_powersetCard]
      exact ⟨fun h => ⟨⟨h.2,h.1.1.2⟩,h.1.2⟩,fun h => ⟨⟨⟨h.1.1.trans htx,h.1.2⟩,h.2⟩,h.1.1⟩⟩
    rw [heq]
    split
    · have := sc T ‹_›; omega
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro e he
    obtain ⟨he,hxe⟩ := Finset.mem_filter.mp he
    exact ‹x ∉ T› ((Finset.mem_powersetCard.mp he).1 hxe)
  have hc' : (∑ e ∈ E, ∑ T ∈ R, if e ⊆ T then 1 else 0) = (R.filter fun T => x ∈ T).card * 2 := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_boole,Nat.cast_id]
    rw [Finset.sum_congr rfl he,← Finset.sum_filter, Finset.sum_const,smul_eq_mul]
  have hh : (∑ e ∈ E, ∑ T ∈ R, if e ⊆ T then 1 else 0) + 3 = E.card := by
    have heq : E.filter (fun e => e ∈ H) = H.filter (fun e => x ∈ e) := by
      ext e
      simp only [E,star,Finset.mem_filter]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hs h.1,h.2⟩,h.1⟩⟩
    have hh' : 3 = ∑ e ∈ E, if e ∈ H then 1 else 0 := by simp only [Finset.sum_boole,Nat.cast_id,heq,hH]
    rw [hh',← Finset.sum_add_distrib]
    apply Eq.trans (b := ∑ _e ∈ E, 1)
    · apply Finset.sum_congr rfl
      intro e hm
      simp only [Finset.sum_boole,Nat.cast_id,h e (Finset.mem_filter.mp hm).1]
      split <;> rfl
    simp
  omega

