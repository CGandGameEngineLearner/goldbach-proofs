import Mathlib

namespace Spill

private theorem fiberSize (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℕ) (p : ℕ) :
    Fintype.card {a : s // f a.val = p} = (s.filter fun a => f a = p).card := by
  let e : {a : s // f a.val = p} ≃ ↥(s.filter fun a => f a = p) :=
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun a => a ∈ s) (fun a => f a = p)).trans
      (Equiv.subtypeEquivRight fun a => by simp only [Finset.mem_filter])
  exact (Fintype.card_congr e).trans (Fintype.card_coe _)

theorem paths {k n : ℕ} (R : ℕ → Finset (ℕ × ℕ))
    (hr : ∀ i ≤ n, (R i).card = k)
    (h : ∀ i < n, ∀ p : ℕ, ((R i).filter fun e => e.2 = p).card =
      ((R (i+1)).filter fun e => e.1 = p).card) :
    ∃ v : ℕ → ℕ → ℕ, (∀ j < k, ∀ i ≤ n, (v j i,v j (i+1)) ∈ R i) ∧
      (∀ i ≤ n, ∀ j < k, ∀ j' < k, v j i = v j' i → v j (i+1) = v j' (i+1) → j = j') := by
  classical
  let E (i : ℕ) (hi : i < n) (p : ℕ) :
      {a : R i // a.val.2 = p} ≃ {a : R (i+1) // a.val.1 = p} :=
    Fintype.equivOfCardEq ((fiberSize (R i) Prod.snd p).trans
      ((h i hi p).trans (fiberSize (R (i+1)) Prod.fst p).symm))
  let F : ∀ i, i ≤ n → Fin k ≃ ↥(R i) :=
    Nat.rec (motive := fun i => i ≤ n → Fin k ≃ ↥(R i))
      (fun hi => (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hr 0 hi])).symm)
      (fun i prev hi => (prev (by omega)).trans (Equiv.ofFiberEquiv (E i hi)))
  let v (j i : ℕ) := if hj : j < k then
    if i = 0 then (F 0 (Nat.zero_le n) ⟨j,hj⟩).val.1
    else if ht : i-1 ≤ n then (F (i-1) ht ⟨j,hj⟩).val.2 else 0
    else 0
  have pair (i : ℕ) (hi : i ≤ n) (j : ℕ) (hj : j < k) :
      (v j i, v j (i+1)) = (F i hi ⟨j,hj⟩).val := by
    apply Prod.ext
    · cases i with
      | zero => simp [v, hj]
      | succ i =>
        simp only [v, dite_eq_left hj, Nat.succ_ne_zero, Nat.succ_sub_one,
          dite_eq_left (show i ≤ n by omega)]
        exact (Equiv.ofFiberEquiv_map (E i hi) (F i (by omega) ⟨j,hj⟩)).symm
    · simp [v, hj, hi]
  refine ⟨v, fun j hj i hi => ?_, fun i hi j hj j' hj' ha hb => ?_⟩
  · rw [pair i hi j hj]
    exact (F i hi ⟨j,hj⟩).property
  · exact congrArg Fin.val ((F i hi).injective (Subtype.ext
      ((pair i hi j hj).symm.trans ((Prod.ext ha hb).trans (pair i hi j' hj')))))

end Spill
