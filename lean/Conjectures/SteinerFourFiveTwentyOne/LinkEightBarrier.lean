import Mathlib

theorem Conjectures.SteinerFourFiveTwentyOne.LinkEightBarrier : (by
    classical
    exact
      ∀ X : Finset (Fin 21), X.card = 16 → ∀ E : Finset (Finset (Fin 21)), (∀ e ∈ E, e ⊆ X) →
      let closed := fun S : Finset (Fin 21) => S ⊆ X ∧ ∀ e ∈ E, e ⊆ S ∨ Disjoint e S
      let n := fun m : ℕ => ((X.powersetCard m).filter (fun S => ∀ e ∈ E, e ⊆ S ∨ Disjoint e S)).card
      let k := if 3 ≤ n 4 then 1 else if 2 ≤ n 4 then 2 else if 1 ≤ n 4 then
        (if 1 ≤ n 6 then 3 else 4) else if 1 ≤ n 6 then 5 else if 1 ≤ n 8 then 6 else 7
      k = 7 → ∀ S, closed S → S.card ≠ 8) := by
  intro X _ E _ closed n k hk S hs hc
  have hn : 1 ≤ n 8 := Finset.card_pos.mpr ⟨S,Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hs.1,hc⟩,hs.2⟩⟩
  unfold k at hk
  split_ifs at hk <;> omega
