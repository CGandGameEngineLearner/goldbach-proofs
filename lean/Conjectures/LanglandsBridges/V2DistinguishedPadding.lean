import Mathlib

theorem Conjectures.LanglandsBridges.V2DistinguishedPadding : (by
  classical
  exact
    ∀ (R K : Type) [CommRing R] [IsDomain R] [Field K] [Algebra R K]
      (p : Ideal R) [p.IsPrime] [Infinite p] (h : Polynomial R) (m : ℕ),
      Function.Injective (algebraMap R K) → h.Monic → Polynomial.X ∣ h →
      h.map (Ideal.Quotient.mk p) = Polynomial.X ^ h.natDegree →
      (h.map (algebraMap R K)).Separable → h.natDegree ≤ m →
      ∃ f : Polynomial R, h ∣ f ∧ f.Monic ∧ f.natDegree = m ∧
        f.map (Ideal.Quotient.mk p) = Polynomial.X ^ m ∧
        (f.map (algebraMap R K)).Separable ∧
        ∃ c : Fin (m-h.natDegree) → R, Function.Injective c ∧
          (∀ i, c i ∈ p ∧ h.eval (c i) ≠ 0) ∧
          f = h * ∏ i, (Polynomial.X - Polynomial.C (c i))) := by
  classical
  intro R K _ _ _ _ p _ _ h m hinj_alg hmonic _ hmod hsep hdeg
  have hhne : h ≠ 0 := hmonic.ne_zero
  have hbuild : ∀ k : ℕ, ∃ c : Fin k → R,
      Function.Injective c ∧ ∀ i, c i ∈ p ∧ h.eval (c i) ≠ 0 := by
    intro k
    induction k with
    | zero =>
      exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
    | succ k ih =>
      obtain ⟨c, hcinj, hcmem⟩ := ih
      have hbad1 : {x : p | x.val ∈ Set.range c}.Finite :=
        (Set.finite_range c).preimage Subtype.val_injective.injOn
      have hbad2 : {x : p | x.val ∈ (h.roots.toFinset : Set R)}.Finite :=
        h.roots.toFinset.finite_toSet.preimage Subtype.val_injective.injOn
      have hbad : {x : p | x.val ∈ Set.range c ∨ x.val ∈ (h.roots.toFinset : Set R)}.Finite :=
        hbad1.union hbad2
      obtain ⟨a, _, ha⟩ := (Set.infinite_univ.sdiff hbad).nonempty
      simp only [Set.mem_ofPred_eq, not_or, Set.mem_range, not_exists] at ha
      have ha_eval : h.eval a.val ≠ 0 := by
        intro hev
        exact ha.2 (by simp [Polynomial.mem_roots hhne, hev])
      refine ⟨Fin.snoc c a.val, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · intro j
          refine Fin.lastCases (fun _ => rfl) ?_ j
          intro j' hij
          rw [Fin.snoc_last, Fin.snoc_castSucc] at hij
          exact (ha.1 j' hij.symm).elim
        · intro i' j
          refine Fin.lastCases ?_ ?_ j
          · intro hij
            rw [Fin.snoc_castSucc, Fin.snoc_last] at hij
            exact (ha.1 i' hij).elim
          · intro j' hij
            rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hij
            exact congrArg Fin.castSucc (hcinj hij)
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · rw [Fin.snoc_last]
          exact ⟨a.property, ha_eval⟩
        · intro j
          rw [Fin.snoc_castSucc]
          exact hcmem j
  obtain ⟨c, hcinj, hcmem⟩ := hbuild (m - h.natDegree)
  let f : Polynomial R := h * ∏ i : Fin (m - h.natDegree), (Polynomial.X - Polynomial.C (c i))
  have hp_monic : (∏ i : Fin (m - h.natDegree), (Polynomial.X - Polynomial.C (c i))).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)
  refine ⟨f, dvd_mul_right _ _, hmonic.mul hp_monic, ?_, ?_, ?_, c, hcinj, hcmem, rfl⟩
  · change (h * ∏ i : Fin (m - h.natDegree), (Polynomial.X - Polynomial.C (c i))).natDegree = m
    rw [Polynomial.natDegree_mul hhne hp_monic.ne_zero,
      Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
    simp
    omega
  · change (h * ∏ i : Fin (m - h.natDegree), (Polynomial.X - Polynomial.C (c i))).map
        (Ideal.Quotient.mk p) = Polynomial.X ^ m
    simp only [Polynomial.map_mul, hmod, Polynomial.map_prod, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C]
    have hzero : ∀ i, Ideal.Quotient.mk p (c i) = 0 :=
      fun i => Ideal.Quotient.eq_zero_iff_mem.mpr (hcmem i).1
    simp [hzero, ← pow_add, Nat.add_sub_of_le hdeg]
  · change ((h * ∏ i : Fin (m - h.natDegree), (Polynomial.X - Polynomial.C (c i))).map
        (algebraMap R K)).Separable
    simp only [Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C]
    have hsep_s : ∀ s : Finset (Fin (m - h.natDegree)),
        (h.map (algebraMap R K) *
          ∏ i ∈ s, (Polynomial.X - Polynomial.C (algebraMap R K (c i)))).Separable := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using hsep
      | @insert a s ha ihs =>
        rw [Finset.prod_insert ha, mul_left_comm, mul_comm (Polynomial.X - Polynomial.C _)]
        refine Polynomial.Separable.mul ihs Polynomial.separable_X_sub_C ?_
        have hev : (h.map (algebraMap R K) *
            ∏ i ∈ s, (Polynomial.X - Polynomial.C (algebraMap R K (c i)))).eval
            (algebraMap R K (c a)) ≠ 0 := by
          rw [Polynomial.eval_mul, Polynomial.eval_map_apply, Polynomial.eval_prod]
          refine mul_ne_zero ?_ ?_
          · intro h0
            exact (hcmem a).2 (hinj_alg (by simpa using h0))
          · refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
            simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
            intro heq
            exact ha (hcinj (hinj_alg heq) ▸ hi)
        exact ((Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr fun hd =>
          hev (by simpa [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot] using hd)).symm
    exact hsep_s Finset.univ
