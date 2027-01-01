import Conjectures.LanglandsBridges.V4BProjectiveSymplecticSiegelBlocks.SplitPiece

namespace SB

variable {k Γ W : Type} [Field k] [Group Γ] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (T : Γ → Module.End k W)

private theorem splitAux (hs : ∀ U, sstable T U → ∃ V, sstable T V ∧ IsCompl U V)
    (d : ℕ) (p : Module.End k W) (hd : Module.finrank k (LinearMap.range p) = d)
    (hp : p * p = p) (hc : ∀ g, Commute p (T g)) :
    ∃ (s : ℕ) (P : Fin s → Module.End k W), (∑ i, P i) = p ∧
      (∀ i, piece T (P i)) ∧ ∀ i j, i ≠ j → P i * P j = 0 := by
  classical
  induction d using Nat.strong_induction_on generalizing p with
  | ind d ih =>
    by_cases hn : p = 0
    · exact ⟨0, (fun _ => 0), by simp [hn], fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    obtain ⟨e, he, hep, hpe, hlt⟩ := splitPiece T hs p hn hp hc
    have hee := he.2.1
    have hqq : (p - e) * (p - e) = p - e := by
      rw [sub_mul, mul_sub, mul_sub, hp, hpe, hep, hee, sub_self, sub_zero]
    have hqc : ∀ g, Commute (p - e) (T g) := fun g => (hc g).sub_left (he.2.2.1 g)
    have hdim := Submodule.finrank_lt_finrank_of_lt hlt
    rw [hd] at hdim
    obtain ⟨s,P,hsum,hP,hPP⟩ := ih _ hdim (p-e) rfl hqq hqc
    have hle (j : Fin s) : e * P j = 0 := by
      have h : (p - e) * P j = P j := by
        rw [← hsum, Finset.sum_mul, Finset.sum_eq_single j]
        · exact (hP j).2.1
        · exact fun i _ hn => hPP i j hn
        · simp
      calc
        e * P j = e * ((p-e) * P j) := congrArg (e * ·) h.symm
        _ = 0 := by rw [← mul_assoc, mul_sub, hep, hee, sub_self, zero_mul]
    have hre (j : Fin s) : P j * e = 0 := by
      have h : P j * (p - e) = P j := by
        rw [← hsum, Finset.mul_sum, Finset.sum_eq_single j]
        · exact (hP j).2.1
        · exact fun i _ hn => hPP j i hn.symm
        · simp
      calc
        P j * e = (P j * (p-e)) * e := congrArg (· * e) h.symm
        _ = 0 := by rw [mul_assoc, sub_mul, hpe, hee, sub_self, mul_zero]
    refine ⟨s + 1, Fin.cons e P, ?_, ?_, ?_⟩
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, hsum]
      abel
    · intro i
      cases i using Fin.cases with
      | zero => exact he
      | succ j => simpa only [Fin.cons_succ] using hP j
    · intro i j hij
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact (hij rfl).elim
      · simp only [Fin.cons_zero, Fin.cons_succ]
        exact hle _
      · simp only [Fin.cons_zero, Fin.cons_succ]
        exact hre _
      · simp only [Fin.cons_succ]
        exact hPP _ _ (fun h => hij (congrArg Fin.succ h))

theorem split (hs : ∀ U, sstable T U → ∃ V, sstable T V ∧ IsCompl U V) :
    ∃ (s : ℕ) (P : Fin s → Module.End k W), (∑ i, P i) = 1 ∧
      (∀ i, piece T (P i)) ∧ ∀ i j, i ≠ j → P i * P j = 0 :=
  splitAux T hs _ 1 rfl (one_mul _) (fun g => Commute.one_left _)

end SB
