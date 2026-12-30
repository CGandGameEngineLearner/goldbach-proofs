import InnerDegree
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A]

theorem period_power (Γ Ξ : Subgroup A) (hd : DiscreteTopology ↥(Γ ⊔ Ξ)) (hs : Ξ ⊓ Γ = ⊥)
    (C : Set A) (hc : IsCompact C) (x : A) (hx : x ∈ Ξ)
    (h : ∀ n : ℕ, ∃ a ∈ Γ, ∃ c ∈ C, x^n = a*c) :
    ∃ m : ℕ, 0 < m ∧ x^m = 1 := by
  choose a ha c hC he using h
  let B := Γ ⊔ Ξ
  have hb (n : ℕ) : c n ∈ B := by
    have hx' : x^n ∈ B := B.pow_mem ((show Ξ ≤ B from le_sup_right) hx) n
    rw [he] at hx'
    exact (Subgroup.mul_mem_cancel_left B ((show Γ ≤ B from le_sup_left) (ha n))).mp hx'
  let S := C ∩ (B : Set A)
  have hf : S.Finite := (hc.inter_right Subgroup.isClosed_of_discreteTopology).finite
    ((isDiscrete_iff_discreteTopology.mpr hd).mono Set.inter_subset_right)
  let : Finite S := hf
  obtain ⟨n,m,hne,hc'⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (⟨c n,hC n,hb n⟩ : S))
  have step (i j : ℕ) (hij : i < j) (e : c i = c j) :
      ∃ r : ℕ, 0 < r ∧ x^r = 1 := by
    refine ⟨j-i,Nat.sub_pos_of_lt hij,?_⟩
    have hΓ : x^(j-i) ∈ Γ := by
      have t : x^(j-i) = x^j * (x^i)⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq,← pow_add,Nat.sub_add_cancel hij.le]
      rw [t,he,he,e,mul_inv_rev]
      simpa [mul_assoc] using Γ.mul_mem (ha j) (Γ.inv_mem (ha i))
    have hbot : x^(j-i) ∈ Ξ ⊓ Γ := ⟨Ξ.pow_mem hx _,hΓ⟩
    rw [hs] at hbot
    exact hbot
  have e : c n = c m := congrArg Subtype.val hc'
  exact (lt_or_gt_of_ne hne).elim (fun h => step n m h e) (fun h => step m n h e.symm)
