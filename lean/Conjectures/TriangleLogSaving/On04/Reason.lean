import Conjectures.TriangleLogSaving.On04.Check
import Conjectures.TriangleLogSaving.On04.Enough

namespace ON04
open Finset OA07Frame OF02Frame OF05 OF04 OO02
open scoped Classical
noncomputable section

lemma sees_eq (t : Bool) (x y : ℕ) (L : List ℕ) :
    sees t x L = sees t y L ↔ (x &&& joint t L = 0 ↔ y &&& joint t L = 0) := by
  rw [Bool.eq_iff_iff]
  simp only [sees,beq_iff_eq]

lemma classified {t : Bool} {k r : ℕ} (hkr : r ≤ k)
    (hshort : r ≤ 2 → k = r) (hcheck : pairsOK t r = true)
    {e f : Item} (he : e ∈ items t) (hf : f ∈ items t) :
    changeable t k (pairSet e.1) (pairSet f.1) ↔ key t r e.2 = key t r f.2 := by
  have hc := List.all_eq_true.mp (List.all_eq_true.mp hcheck _ (in_vals he)) _ (in_vals hf)
  unfold certify at hc
  constructor
  · intro h
    by_contra hn
    rw [ite_eq_right hn] at hc
    obtain ⟨L,hL,hz⟩ := List.any_eq_true.mp hc
    obtain ⟨h0,h1⟩ := Bool.and_eq_true_iff.mp hz
    obtain ⟨hne,hl,ha,hb⟩ := of_decide_eq_true h0
    have hm : ∀ v ∈ L, v ∈ labels t := by
      intro v hv
      have hr := List.all_eq_true.mp (probe_data t) L hL
      exact vals_iff.mp (List.contains_iff_mem.mp (List.all_eq_true.mp hr v hv))
    exact bne_iff_ne.mp h1 ((sees_eq _ _ _ _).mpr
      (use_context he hf h hm hne (hl.trans hkr) ha hb))
  · intro h
    rw [ite_eq_left h] at hc
    apply enough he hf
    rcases Bool.or_eq_true_iff.mp hc with h | h
    · exact Or.inl (beq_iff_eq.mp h)
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h2,h1⟩ := Bool.and_eq_true_iff.mp ha
    have hr := of_decide_eq_true h2
    refine Or.inr ⟨(hshort hr).trans_le hr,?_,?_⟩
    · intro a h
      exact (sees_eq _ _ _ _).mp
        (beq_iff_eq.mp (List.all_eq_true.mp h1 a (vals_iff.mpr h)))
    · intro hk a ha b hb'
      have hr2 : r = 2 := (hshort hr).symm.trans hk
      have hall := (Bool.or_eq_true_iff.mp hb).resolve_left fun hn => bne_iff_ne.mp hn hr2
      have hrow := List.all_eq_true.mp hall a (vals_iff.mpr ha)
      exact (sees_eq _ _ _ _).mp
        (beq_iff_eq.mp (List.all_eq_true.mp hrow b (vals_iff.mpr hb')))

end
end ON04
