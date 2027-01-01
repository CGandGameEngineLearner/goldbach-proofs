import Conjectures.LanglandsBridges.V4BSiegelRootExchangeChain.Cuts

namespace BR

private def Ready {m : ℕ} (step : Masks m → Masks m → Prop) :=
  ∀ (C D : Masks m) (i j k : Fin m), i < j → (i,j) ∈ C.1 →
    let B : Masks m := (C.1 \ {(i,j)}, C.2)
    (D = B ∨ (i.val + 1 = k.val ∧ k < j ∧ (k,j) ∉ C.2 ∧
      D = (B.1, insert (k,j) B.2))) → Reg C → Reg B → Reg D → step C D

private theorem oneStep {m : ℕ} {step : Masks m → Masks m → Prop} (ready : Ready step)
    (i j : ℕ) (hi : i < m) (hj : j < m) :
    Relation.ReflTransGen step (cut m i (j+1)) (cut m i j) := by
  by_cases hit : i < j ∧ m ≤ i+j
  · let a : Fin m := ⟨i,hi⟩
    let b : Fin m := ⟨j,hj⟩
    have e : (cut m i j).1 = (cut m i (j+1)).1 \ {(a,b)} := by
      ext ⟨r,s⟩
      simp only [cut,Set.mem_setOf_eq,Set.mem_sdiff,Set.mem_singleton_iff,
        Prod.mk.injEq,Fin.ext_iff,a,b]
      omega
    have hr : Reg ((cut m i (j+1)).1 \ {(a,b)}, (cut m i (j+1)).2) := by
      refine ⟨?_,(cutReg m i (j+1)).up,?_⟩
      · rw [← e]
        exact (cutReg m i j).down
      · intro x y z t h h'
        apply (cutReg m i (j+1)).cross x y z t _ h'
        exact h.imp (fun p => p.1) (fun p => p.1)
    have ha : a < b := hit.1
    have hab : (a,b) ∈ (cut m i (j+1)).1 :=
      ⟨ha,Or.inr (Or.inr ⟨rfl,Nat.lt_succ_self _⟩)⟩
    apply Relation.ReflTransGen.single
    by_cases hk : i+1 < j
    · let k : Fin m := ⟨i+1,hk.trans hj⟩
      refine ready _ _ a b k ha hab (.inr ⟨rfl,hk,?_,Prod.ext e ?_⟩)
        (cutReg _ _ _) hr (cutReg _ _ _)
      · simp [cut,k,b]
      · ext ⟨r,s⟩
        simp only [cut,Set.mem_setOf_eq,Set.mem_insert_iff,Prod.mk.injEq,Fin.ext_iff,k,b]
        omega
    · refine ready _ _ a b a ha hab (.inl (Prod.ext e ?_)) (cutReg _ _ _) hr (cutReg _ _ _)
      ext ⟨r,s⟩
      simp only [cut,Set.mem_setOf_eq]
      omega
  · have eq : cut m i (j+1) = cut m i j := by
      apply Prod.ext <;> ext ⟨r,s⟩ <;> simp only [cut,Set.mem_setOf_eq] <;> omega
    rw [eq]

theorem path (n : ℕ) (_hn : 2 ≤ n) :
    let m := 2*n
    let I := Fin m
    let masks := Masks m
    let start : masks := ({p | p.1 < p.2}, ∅)
    let goal : masks := ({p | p.1 < p.2 ∧ p.1.val + p.2.val < m},
      {p | p.1 < p.2 ∧ m < p.1.val + p.2.val})
    ∀ step : masks → masks → Prop,
    (∀ (C D : masks) (i j k : I), i < j → (i,j) ∈ C.1 →
      let B : masks := (C.1 \ {(i,j)}, C.2)
      (D = B ∨ (i.val + 1 = k.val ∧ k < j ∧ (k,j) ∉ C.2 ∧
        D = (B.1, insert (k,j) B.2))) → Reg C → Reg B → Reg D → step C D) →
    Relation.ReflTransGen step start goal := by
  intro m I masks start goal step ready
  have row (i : ℕ) (hi : i < m) (j : ℕ) (hj : j ≤ m) :
      Relation.ReflTransGen step (cut m i j) (cut m i 0) := by
    induction j with
    | zero => exact .refl
    | succ j ih => exact (oneStep (step:=step) ready i j hi hj).trans (ih (by omega))
  have whole (i : ℕ) (hi : i ≤ m) :
      Relation.ReflTransGen step (cut m i 0) (cut m 0 0) := by
    induction i with
    | zero => exact .refl
    | succ i ih =>
      have eq : cut m (i+1) 0 = cut m i m := by
        apply Prod.ext <;> ext ⟨r,s⟩ <;> simp only [cut,Set.mem_setOf_eq] <;> omega
      rw [eq]
      exact (row i hi m le_rfl).trans (ih (by omega))
  have e₁ : start = cut m m 0 := by
    apply Prod.ext <;> ext ⟨r,s⟩ <;>
      simp only [start,cut,Set.mem_setOf_eq,Set.notMem_empty, false_iff] <;> omega
  have e₂ : goal = cut m 0 0 := by
    apply Prod.ext <;> ext ⟨r,s⟩ <;> simp only [goal,cut,Set.mem_setOf_eq] <;> omega
  rw [e₁,e₂]
  exact whole m le_rfl
end BR