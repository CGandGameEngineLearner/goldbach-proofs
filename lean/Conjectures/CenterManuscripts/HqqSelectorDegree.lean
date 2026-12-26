import Mathlib

open MvPolynomial Finset

theorem Conjectures.CenterManuscripts.HqqSelectorDegree : (by
  classical
  exact ∀ n m D : ℕ, ∀ P : Fin m → MvPolynomial (Fin n) ℤ, (∀ i, (P i).totalDegree ≤ D) → ∃ H : MvPolynomial (Option (Fin n)) ℤ, H.totalDegree ≤ max (4*D+2*(m-1)) (3*m) ∧ ∀ z : ℚ, ∀ x : (Fin n → ℚ), (MvPolynomial.aeval (fun i : Option (Fin n) => i.elim z x) H = 0 ↔ ∃ i : Fin m, z = 2*((i.val:ℚ)+1) ∧ MvPolynomial.aeval x (P i) = 0)) := by
  classical
  intro n m D P hp
  let a (i : Fin m) : ℚ := 2*((i.val:ℚ)+1)
  let L (i : Fin m) : MvPolynomial (Option (Fin n)) ℤ :=
    X none - C (2*((i.val:ℤ)+1))
  let B (s : Finset (Fin m)) := ∏ j ∈ s, L j
  let V (i : Fin m) := rename some (P i) * B (univ.erase i)
  refine ⟨(B univ)^2 + ∑ i, (V i)^2, ?_, ?_⟩
  · have bd (s : Finset (Fin m)) : (B s).totalDegree ≤ s.card := by
      refine (totalDegree_finsetProd s L).trans ?_
      have le (i : Fin m) : (L i).totalDegree ≤ 1 :=
        (totalDegree_sub_C_le _ _).trans (totalDegree_X _).le
      simpa using sum_le_sum (s := s) (fun i _ => le i)
    apply (totalDegree_add _ _).trans
    refine max_le ?_ (totalDegree_finsetSum_le ?_)
    · apply (totalDegree_pow _ _).trans
      have h := bd univ
      rw [card_univ,Fintype.card_fin] at h
      omega
    · intro i _
      apply (totalDegree_pow _ _).trans
      have hv : (V i).totalDegree ≤ D+(m-1) := by
        refine (totalDegree_mul _ _).trans (Nat.add_le_add
          ((totalDegree_rename_le _ _).trans (hp i)) ?_)
        simpa using bd (univ.erase i)
      omega
  intro z x
  let e : MvPolynomial (Option (Fin n)) ℤ →ₐ[ℤ] ℚ :=
    aeval (fun i : Option (Fin n) => i.elim z x)
  have ev (i : Fin m) : e (L i) = z - a i := by
    simp [e,L,a]
  have ren (i : Fin m) : e (rename some (P i)) = aeval x (P i) := by
    unfold e
    rw [aeval_rename]
    rfl
  have inj : Function.Injective a := by
    intro i j h
    apply Fin.ext
    have eq : (i.val : ℚ) = (j.val : ℚ) := by unfold a at h; linarith
    exact_mod_cast eq
  have node (s : Finset (Fin m)) : e (B s) = 0 ↔ ∃ i ∈ s, z = a i := by
    simp only [B,map_prod,ev,prod_eq_zero_iff,sub_eq_zero]
  change e _ = 0 ↔ ∃ i, z = a i ∧ aeval x (P i) = 0
  rw [map_add,map_pow,map_sum]
  simp only [map_pow]
  constructor
  · intro h
    have nn : 0 ≤ ∑ i, e (V i) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have hb : e (B univ) = 0 := by nlinarith [sq_nonneg (e (B univ))]
    obtain ⟨i,_,hi⟩ := (node univ).mp hb
    have vi : e (V i) = 0 := by
      have le := single_le_sum (f := fun j => e (V j) ^ 2)
        (fun _ _ => sq_nonneg _) (mem_univ i)
      nlinarith [sq_nonneg (e (V i)),sq_nonneg (e (B univ))]
    have nz : e (B (univ.erase i)) ≠ 0 := by
      intro hh
      obtain ⟨j,hj,eq⟩ := (node _).mp hh
      exact (mem_erase.mp hj).1 (inj (eq.symm.trans hi))
    unfold V at vi
    rw [map_mul,ren] at vi
    exact ⟨i,hi,(mul_eq_zero.mp vi).resolve_right nz⟩
  · rintro ⟨i,hi,pi⟩
    have hb := (node univ).mpr ⟨i,mem_univ _,hi⟩
    rw [hb,zero_pow (by decide : 2 ≠ 0),zero_add]
    apply sum_eq_zero
    intro j _
    unfold V
    rw [map_mul,ren]
    by_cases hj : i = j
    · subst j
      simp [pi]
    · have hz := (node (univ.erase j)).mpr ⟨i,mem_erase.mpr ⟨hj,mem_univ _⟩,hi⟩
      simp [hz]
