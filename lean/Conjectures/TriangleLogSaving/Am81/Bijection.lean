import Conjectures.TriangleLogSaving.Am81.Encoding
noncomputable section
namespace ScaleGap
open BH04 Finset
open scoped Classical
variable {P : ℕ → Bool} {n : ℕ}

lemma expanded_eq (P : ℕ → Bool) (hn : 1 ≤ n) : expanded P n = d P n := by
  rw [d,ite_eq_right (by omega : n ≠ 0),expanded]
  symm
  refine card_bij (fun f _ => filled f) ?_ ?_ ?_
  · intro f hf
    obtain ⟨_,hp,ha⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨mem_univ _,(allowed f).mpr ha,(factors f).trans hp⟩
  · intro f _ g _ h
    funext i
    exact (filled_at f i).symm.trans ((congrFun h (index i)).trans (filled_at g i))
  · intro v hv
    obtain ⟨_,ha,hp⟩ := mem_filter.mp hv
    let f := fun i : Fin (n-1) => v (index i)
    have he : filled f = v := by
      funext i
      by_cases hh : 2 ≤ i.val
      · obtain ⟨j,rfl⟩ := range_hit i hh
        exact filled_at f j
      rw [ha i (fun hu => hh (mem_Icc.mp (mem_filter.mp hu).1).1)]
      simp [filled,hh]
    refine ⟨f,mem_filter.mpr ⟨mem_univ _,?_,(allowed f).mp ?_⟩,he⟩
    · rw [←factors f,he];exact hp
    · rw [he];exact ha

lemma powers_eq (P : ℕ → Bool) (n : ℕ) : powers P n = L P n := by
  rw [powers,basis,sum_filter,L]
  apply sum_congr rfl
  intro p hp
  have h2 := (mem_Icc.mp hp).1
  have he : p ∈ baseSet P ↔ P p = true := ⟨fun h => h.2,fun h => ⟨h2,h⟩⟩
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  by_cases hc : 0 < ((Icc 1 n).filter fun k : ℕ => p^k = n).card
  · have hu : ((Icc 1 n).filter fun k : ℕ => p^k = n).card ≤ 1 := by
      refine card_le_one.mpr fun i hi j hj => Nat.pow_right_injective h2 ?_
      exact (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
    simp [he,show ((Icc 1 n).filter fun k : ℕ => p^k = n).card = 1 by omega]
  simp [he,show ((Icc 1 n).filter fun k : ℕ => p^k = n).card = 0 by omega]
end ScaleGap
