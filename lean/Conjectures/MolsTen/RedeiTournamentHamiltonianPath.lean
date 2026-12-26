import Mathlib

theorem Conjectures.MolsTen.RedeiTournamentHamiltonianPath : ∀ (α : Type) (beats : α → α → Prop), (∀ a b, a ≠ b → beats a b ∨ beats b a) → (∀ a b, beats a b → ¬ beats b a) → ∀ l : List α, l.Nodup → ∃ l' : List α, List.Perm l' l ∧ List.IsChain beats l' := by
  intro α beats htot hanti
  classical
  have hinsert : ∀ (x : α) (l : List α), List.IsChain beats l → x ∉ l →
      ∃ l' : List α, List.Perm l' (x :: l) ∧ List.IsChain beats l' ∧
        ∀ c : α, beats c x → (∀ b ∈ l.head?, beats c b) → List.IsChain beats (c :: l') := by
    intro x l
    induction l with
    | nil =>
      intro _ _
      refine ⟨[x], List.Perm.refl _, List.IsChain.singleton x, ?_⟩
      intro c hc _
      rw [List.isChain_cons]
      exact ⟨by simpa using hc, List.IsChain.singleton x⟩
    | cons a l ih =>
      intro hchain hx
      rw [List.mem_cons, not_or] at hx
      obtain ⟨hxane, hxnot⟩ := hx
      rw [List.isChain_cons] at hchain
      obtain ⟨hhead, hchainl⟩ := hchain
      by_cases hxa : beats x a
      · have hchainx : List.IsChain beats (x :: a :: l) :=
          List.isChain_cons.mpr ⟨by simpa using hxa, List.isChain_cons.mpr ⟨hhead, hchainl⟩⟩
        refine ⟨x :: a :: l, List.Perm.refl _, hchainx, ?_⟩
        intro c hc _
        rw [List.isChain_cons]
        exact ⟨by simpa using hc, hchainx⟩
      · have hax : beats a x := by
          rcases htot a x (Ne.symm hxane) with h | h
          · exact h
          · exact absurd h hxa
        obtain ⟨l', hperm, hchain', hprop⟩ := ih hchainl hxnot
        have hchaina : List.IsChain beats (a :: l') := hprop a hax hhead
        refine ⟨a :: l', List.Perm.trans (List.Perm.cons a hperm) (List.Perm.swap x a l),
          hchaina, ?_⟩
        intro c hc hchead
        have hca : beats c a := hchead a (by simp)
        rw [List.isChain_cons]
        exact ⟨by simpa using hca, hchaina⟩
  intro l
  induction l with
  | nil =>
    intro _
    exact ⟨[], List.Perm.refl _, List.IsChain.nil⟩
  | cons x l ih =>
    intro hnd
    rw [List.nodup_cons] at hnd
    obtain ⟨hxnot, hndl⟩ := hnd
    obtain ⟨l', hperm, hchain⟩ := ih hndl
    have hxnot' : x ∉ l' := fun hmem => hxnot (hperm.subset hmem)
    obtain ⟨l'', hperm'', hchain'', -⟩ := hinsert x l' hchain hxnot'
    exact ⟨l'', List.Perm.trans hperm'' (List.Perm.cons x hperm), hchain''⟩
