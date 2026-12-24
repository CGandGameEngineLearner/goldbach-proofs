import Mathlib

theorem Conjectures.CenterManuscripts.GenusOneCandidatesFromFibres : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y); let one := fun l => absq l ∧ ¬ high l ∧ ¬ par l; let bad := fun l (u : ℚ × ℚ) => u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly l)) = 0; let S := fun l => {u : ℚ × ℚ | u ∈ Z l ∧ ¬ bad l u}; let W := fun (a b : ℚ) => (⟨0,0,0,a,b⟩ : WeierstrassCurve ℚ); let q := fun l => MvPolynomial.map (Int.castRingHom ℚ) (poly l); let ev := fun l (u : ℚ × ℚ) => MvPolynomial.aeval ![u.1,u.2] (poly l); let D := ℚ × ℚ × List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ); let good := fun l (t : D) => let a := t.1; let b := t.2.1; let r := q t.2.2.1; let s := q t.2.2.2.1; let d := q t.2.2.2.2; (W a b).IsElliptic ∧ ¬ (q l ∣ d) ∧ (∀ c : ℚ, ¬ (q l ∣ r - MvPolynomial.C c * d)) ∧ q l ∣ s^2*d - (r^3 + MvPolynomial.C a*r*d^2 + MvPolynomial.C b*d^3); let hit := fun l (t : D) (v : List ℚ) => {u : ℚ × ℚ | u ∈ S l ∧ (ev t.2.2.2.2 u = 0 ∨ ev t.2.2.1 u / ev t.2.2.2.2 u ∈ v)}; (∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], let T := {P : E.toAffine.Point | ∃ n : ℕ, 0 < n ∧ n • P = 0}; T.Finite ∧ T.ncard ≤ 16) → (∃ f : List (ℤ × ℕ × ℕ) →. D, Partrec f ∧ ∀ l, one l → ∃ t ∈ f l, good l t) → (∀ l, one l → (Z l).Finite → (S l).Nonempty → ∀ t : D, good l t → Finite (W t.1 t.2.1).toAffine.Point) → (∀ l, one l → (Z l).Finite → (S l).Nonempty → ∃ (E : WeierstrassCurve ℚ) (_h : E.IsElliptic), Finite E.toAffine.Point ∧ Nonempty (↥(S l) ↪ E.toAffine.Point)) → (∃ k : ℚ × ℚ →. List ℚ, Partrec k ∧ ∀ a b : ℚ, ∀ [h : (W a b).IsElliptic], ∃ v ∈ k (a,b), ∀ x y : ℚ, ∀ p : (W a b).toAffine.Nonsingular x y, ∀ j : ℕ, 1 ≤ j → j ≤ 16 → j • (WeierstrassCurve.Affine.Point.some x y p : (W a b).toAffine.Point) = 0 → x ∈ v) → (∃ g : List (ℤ × ℕ × ℕ) × D × List ℚ →. List (ℚ × ℚ), Partrec g ∧ ∀ l, one l → ∀ t : D, good l t → ∀ v, ∃ w ∈ g (l,t,v), w.Nodup ∧ ∀ u, (u ∈ w ↔ u ∈ hit l t v)) → (∃ f : List (ℤ × ℕ × ℕ) →. List (ℚ × ℚ), Partrec f ∧ ∀ l, one l → ∃ v ∈ f l, v.Nodup ∧ v.length ≤ 16 ∧ (∀ u ∈ v, u ∈ Z l ∧ ¬ bad l u) ∧ ((Z l).Finite → ∀ u ∈ Z l, ¬ bad l u → u ∈ v))) := by
  intro poly Z absq high K par one bad S W q ev D good hit hM hf hfin hemb hk hg
  have hcard : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], Finite E.toAffine.Point →
      Nat.card E.toAffine.Point ≤ 16 := by
    intro E hE hF
    obtain ⟨_, hT⟩ := @hM E hE
    have huniv : {P : E.toAffine.Point | ∃ n : ℕ, 0 < n ∧ n • P = 0} = Set.univ := by
      ext P
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      exact ⟨addOrderOf P, addOrderOf_pos P, addOrderOf_nsmul_eq_zero P⟩
    rw [huniv, Set.ncard_univ] at hT
    exact hT
  have hevq : ∀ (m : List (ℤ × ℕ × ℕ)) (u : ℚ × ℚ),
      MvPolynomial.aeval ![u.1, u.2] (q m) = ev m u := by
    intro m u
    show MvPolynomial.aeval ![u.1, u.2] (MvPolynomial.map (Int.castRingHom ℚ) (poly m)) = _
    rw [← algebraMap_int_eq, MvPolynomial.aeval_map_algebraMap]
  obtain ⟨f1, hf1p, hf1s⟩ := hf
  obtain ⟨k, hkp, hks⟩ := hk
  obtain ⟨g, hgp, hgs⟩ := hg
  refine ⟨fun l => (f1 l).bind fun t => (k (t.1, t.2.1)).bind fun v =>
    (g (l, t, v)).map (List.take 16), ?_, ?_⟩
  · refine hf1p.bind ?_
    refine Partrec.bind (hkp.comp ((Computable.fst.comp Computable.snd).pair
      (Computable.fst.comp (Computable.snd.comp Computable.snd)))) ?_
    refine Partrec.map (hgp.comp ((Computable.fst.comp Computable.fst).pair
      ((Computable.snd.comp Computable.fst).pair Computable.snd))) ?_
    exact (Primrec.list_take.comp (Primrec.const 16) Primrec.snd).to_comp
  · intro l hl
    obtain ⟨t, ht, hgood⟩ := hf1s l hl
    obtain ⟨hell, hnd, hnc, hdiv⟩ := hgood
    haveI : (W t.1 t.2.1).IsElliptic := hell
    obtain ⟨v, hv, hvx⟩ := hks t.1 t.2.1
    obtain ⟨w, hw, hwn, hwm⟩ := hgs l hl t ⟨hell, hnd, hnc, hdiv⟩ v
    refine ⟨w.take 16, ?_, hwn.sublist (List.take_sublist _ _), List.length_take_le _ _, ?_, ?_⟩
    · simp only [Part.mem_bind_iff, Part.mem_map_iff]
      exact ⟨t, ht, v, hv, w, hw, rfl⟩
    · intro u hu
      exact ((hwm u).1 (List.mem_of_mem_take hu)).1
    · intro hZ u hu hb
      have hS : u ∈ S l := ⟨hu, hb⟩
      obtain ⟨E, hE, hEfin, ⟨emb⟩⟩ := hemb l hl hZ ⟨u, hS⟩
      have hWfin := hfin l hl hZ ⟨u, hS⟩ t ⟨hell, hnd, hnc, hdiv⟩
      have hSfin : (S l).Finite := by
        haveI : Finite (S l) := Finite.of_injective emb emb.injective
        exact Set.toFinite _
      have hcS : (S l).ncard ≤ 16 := by
        haveI := hEfin
        have h1 : Nat.card (S l) ≤ Nat.card E.toAffine.Point :=
          Finite.card_le_of_embedding emb
        rw [Nat.card_coe_set_eq] at h1
        exact h1.trans (@hcard E hE hEfin)
      have cover : ∀ p ∈ S l, ev t.2.2.2.2 p = 0 ∨ ev t.2.2.1 p / ev t.2.2.2.2 p ∈ v := by
        intro p hp
        by_cases hd : ev t.2.2.2.2 p = 0
        · exact Or.inl hd
        right
        obtain ⟨c, hc⟩ := hdiv
        have h0 := congrArg (MvPolynomial.aeval ![p.1, p.2]) hc
        simp only [map_sub, map_add, map_mul, map_pow, MvPolynomial.aeval_C, hevq] at h0
        have hz : ev l p = 0 := hp.1
        rw [hz, zero_mul] at h0
        set R := ev t.2.2.1 p
        set Sv := ev t.2.2.2.1 p
        set Dv := ev t.2.2.2.2 p
        have hnsg : (W t.1 t.2.1).toAffine.Nonsingular (R / Dv) (Sv / Dv) := by
          rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, WeierstrassCurve.Affine.equation_iff]
          simp only [W]
          simp only [Algebra.algebraMap_self, RingHom.id_apply] at h0
          field_simp
          linear_combination h0
        have hfin' := hWfin
        let P : (W t.1 t.2.1).toAffine.Point := WeierstrassCurve.Affine.Point.some _ _ hnsg
        have hle : addOrderOf P ≤ 16 :=
          (addOrderOf_le_card (x := P)).trans (hcard _ hWfin)
        exact hvx (R / Dv) (Sv / Dv) hnsg (addOrderOf P) (addOrderOf_pos P) hle
          (addOrderOf_nsmul_eq_zero P)
      have hall : ∀ p ∈ S l, p ∈ w := fun p hp => (hwm p).2 ⟨hp, cover p hp⟩
      have hlen : w.length ≤ 16 := by
        rw [← List.toFinset_card_of_nodup hwn]
        refine le_trans ?_ hcS
        rw [← Set.ncard_coe_finset]
        refine Set.ncard_le_ncard ?_ hSfin
        intro p hp
        exact ((hwm p).1 (List.mem_toFinset.1 hp)).1
      rw [List.take_of_length_le hlen]
      exact hall u hS
