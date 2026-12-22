import Mathlib

theorem Conjectures.Goldbach.BsdClosureRadcomMultisetMapSplit :
    (by classical exact ∀ {ι κ : Type*} {t : Multiset ι} {f : ι → κ}
      {u v : Multiset κ}, Multiset.map f t = u + v →
      ∃ a b : Multiset ι, t = a + b ∧ Multiset.map f a = u ∧
        Multiset.map f b = v) := by
  classical
  intro ι κ t f u v h
  have aux : ∀ (w : Multiset κ) (s : Multiset ι) (z : Multiset κ),
      Multiset.map f s = w + z →
      ∃ a b : Multiset ι,
        s = a + b ∧ Multiset.map f a = w ∧ Multiset.map f b = z := by
    intro w
    induction w using Multiset.induction_on with
    | empty =>
        intro s z hs
        refine ⟨0, s, ?_, ?_, ?_⟩
        · simp
        · simp
        · simpa using hs
    | cons x w' ih =>
        intro s z hs
        rw [Multiset.cons_add] at hs
        obtain ⟨a, ha, hfa, herase⟩ :=
          (Multiset.map_eq_cons f s (w' + z) x).mpr hs
        obtain ⟨a', b', hsb, hma, hmb⟩ := ih (s.erase a) z herase
        refine ⟨a ::ₘ a', b', ?_, ?_, hmb⟩
        · rw [← Multiset.cons_erase ha, hsb, ← Multiset.cons_add]
        · rw [Multiset.map_cons, hfa, hma]
  exact aux u t v h
