import Mathlib

theorem US.compress {G V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (f : G → Module.End ℂ V) (M : Submodule ℂ V) [FiniteDimensional ℂ M]
    (h : ∀ x ∈ M, x ≠ 0 → ∃ g, f g x ≠ 0) :
    ∃ S : Finset G, S.card ≤ Module.finrank ℂ M ∧
      ∀ x ∈ M, x ≠ 0 → ∃ g ∈ S, f g x ≠ 0 := by
  classical
  induction hd : Module.finrank ℂ M using Nat.strong_induction_on generalizing M with
  | ind n ih =>
    by_cases he : M = ⊥
    · exact ⟨∅,Nat.zero_le _,fun x hx hn => False.elim (hn (by simpa [he] using hx))⟩
    obtain ⟨x,hx,hne⟩ := M.ne_bot_iff.mp he
    obtain ⟨g,hg⟩ := h x hx hne
    let N := M ⊓ (f g).ker
    have hlt : N < M := lt_of_le_not_ge inf_le_left
      (fun e => hg (LinearMap.mem_ker.mp (e hx).2))
    have hdim := Submodule.finrank_lt_finrank_of_lt hlt
    rw [hd] at hdim
    haveI : FiniteDimensional ℂ N := Submodule.finiteDimensional_of_le hlt.le
    obtain ⟨S,hs,ht⟩ := ih _ hdim N (fun y hy => h y hy.1) rfl
    refine ⟨insert g S,(Finset.card_insert_le g S).trans (by omega),?_⟩
    intro y hy hny
    by_cases e : f g y = 0
    · obtain ⟨b,hb,hb'⟩ := ht y ⟨hy,e⟩ hny
      exact ⟨b,Finset.mem_insert_of_mem hb,hb'⟩
    · exact ⟨g,Finset.mem_insert_self _ _,e⟩
