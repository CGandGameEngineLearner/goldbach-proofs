import Conjectures.TriangleLogSaving.On04.Foundation

namespace ON04
open OO02 OF04 OF05 Finset
open scoped Classical
noncomputable section

private lemma inserted_fail {t : Bool} {H : Family} {e : Item}
    (he : e ∈ items t) (hs : H ⊆ V t) (hne : pairSet e.1 ∉ H) (hc : 1 ≤ H.card) :
    ¬ works t (insert (pairSet e.1) H) ↔
      ∃ i < size t, e.2.testBit i = true ∧ H ⊆ block t i := by
  have hv : pairSet e.1 ∈ V t := item_mem he
  have hcard : 2 ≤ (insert (pairSet e.1) H).card := by
    rw [card_insert_of_notMem hne]
    omega
  rw [fail_iff (insert_subset hv hs) hcard]
  simp only [insert_subset_iff,has_bit he]

theorem enough {t : Bool} {k : ℕ} {e f : Item} (he : e ∈ items t) (hf : f ∈ items t)
    (h : e.2 = f.2 ∨ (k ≤ 2 ∧
      (∀ a ∈ labels t, (e.2 &&& joint t [a] = 0 ↔ f.2 &&& joint t [a] = 0)) ∧
      (k = 2 → ∀ a ∈ labels t, ∀ b ∈ labels t,
        (e.2 &&& joint t [a,b] = 0 ↔ f.2 &&& joint t [a,b] = 0)))) :
    changeable t k (pairSet e.1) (pairSet f.1) := by
  intro H hH hE hF hc hk
  have hs := mem_powerset.mp hH
  rcases h with eq | ⟨hk',h1,h2⟩
  · apply not_iff_not.mp
    rw [inserted_fail he hs hE hc,inserted_fail hf hs hF hc,eq]
  have hn : H.Nonempty := card_pos.mp (by omega)
  have aux (L : List ℕ) (hL : ∀ i, H ⊆ block t i ↔ ∀ a ∈ L, a.testBit i = true)
      (hz : e.2 &&& joint t L = 0 ↔ f.2 &&& joint t L = 0) :
      works t (insert (pairSet e.1) H) ↔ works t (insert (pairSet f.1) H) :=
    (ON04.insert_iff he hs hn hE hL).trans
      (hz.trans (ON04.insert_iff hf hs hn hF hL).symm)
  have lab {a : Item} (ha : a ∈ items t) : a.2 ∈ labels t :=
    List.mem_map.mpr ⟨a,ha,rfl⟩
  by_cases hcard : H.card = 1
  · obtain ⟨C,hC⟩ := card_eq_one.mp hcard
    obtain ⟨a,ha,ea⟩ := included (hs (show C ∈ H by rw [hC]; simp))
    refine aux [a.2] ?_ (h1 a.2 (lab ha))
    intro i
    rw [hC,← ea,singleton_subset_iff,has_bit ha]
    simp
  · obtain ⟨C,D,_,hCD⟩ := card_eq_two.mp (show H.card = 2 by omega)
    obtain ⟨a,ha,ea⟩ := included (hs (show C ∈ H by rw [hCD]; simp))
    obtain ⟨b,hb,eb⟩ := included (hs (show D ∈ H by rw [hCD]; simp))
    refine aux [a.2,b.2] ?_ (h2 (by omega) a.2 (lab ha) b.2 (lab hb))
    intro i
    rw [hCD,← ea,← eb,insert_subset_iff,singleton_subset_iff,has_bit ha,has_bit hb]
    simp

end
end ON04
