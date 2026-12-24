import Mathlib

/-
Taoyu Zhu, 有理数域上的二元希尔伯特第十问题, §6, manuscript v7.2 (6a1c1f1dbf).
The computable case split uses the option-elimination pattern from the
earlier PlaneModelFromPointed proof. Only the affine list needs checking.
If it is empty, coverage suffices even with points at infinity.
-/
theorem Conjectures.CenterManuscripts.CubicQueryFromDivisor : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y); let one := fun l => absq l ∧ ¬ high l ∧ ¬ par l; let bad := fun l (u : ℚ × ℚ) => u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly l)) = 0; let C := fun l => one l ∧ (poly l).totalDegree = 3 ∧ ∀ u, ¬ bad l u; let D := fun l : List (ℤ × ℕ × ℕ) => {v : Option ℚ | let x : ℚ := if v.isSome then 1 else 0; let y : ℚ := v.getD 1; ((l.filter (fun t => t.2.1 + t.2.2 == 3)).map (fun t => (t.1 : ℚ) * x^t.2.1 * y^t.2.2)).sum = 0}; (∃ f : List (ℤ × ℕ × ℕ) →. (List (ℚ × ℚ) × List (Option ℚ)), Partrec f ∧ ∀ l, C l → ∃ v ∈ f l, v.1.Nodup ∧ v.2.Nodup ∧ v.1.length + v.2.length ≤ 16 ∧ (∀ u ∈ v.1, u ∈ Z l) ∧ (∀ t, t ∈ v.2 ↔ t ∈ D l) ∧ ((Z l).Finite → ∀ u ∈ Z l, u ∈ v.1)) → (∃ f : List (ℤ × ℕ × ℕ) × (List (ℚ × ℚ) × List (Option ℚ)) →. List (ℤ × ℕ × ℕ), Partrec f ∧ ∀ l B T, C l → B.Nodup → T.Nodup → (∀ u ∈ B, u ∈ Z l) → (∀ t, t ∈ T ↔ t ∈ D l) → 0 < B.length + T.length → ∃ w ∈ f (l,B,T), one w ∧ (∀ v, ¬ bad w v) ∧ (poly w).totalDegree = max 3 (B.length + T.length) ∧ Nonempty (Z w ≃ {u : ℚ × ℚ | u ∈ Z l ∧ u ∉ B})) → (∃ f : List (ℤ × ℕ × ℕ) →. List (ℤ × ℕ × ℕ), Partrec f ∧ ∀ l, one l → (poly l).totalDegree = 3 → (∀ v, ¬ bad l v) → ∃ w ∈ f l, one w ∧ (∀ v, ¬ bad w v) ∧ (3 ≤ (poly w).totalDegree ∧ (poly w).totalDegree ≤ 16) ∧ ((Z l).Infinite ↔ (Z w).Nonempty) ∧ ((Z l).Infinite ↔ (Z w).Infinite))) := by
  classical
  intro poly Z absq high K par one bad C D h₁ h₂
  obtain ⟨tables, ht, tab⟩ := h₁
  obtain ⟨pad, hp, model⟩ := h₂
  let next : List (ℤ × ℕ × ℕ) → (List (ℚ × ℚ) × List (Option ℚ)) →
      Part (List (ℤ × ℕ × ℕ)) := fun l v =>
    Option.casesOn v.1.head? (Part.some l) fun _ => pad (l,v)
  have recNext : Partrec₂ next := by
    have rr : Partrec₂ (fun a : List (ℤ × ℕ × ℕ) × (List (ℚ × ℚ) × List (Option ℚ)) =>
        fun _ : ℚ × ℚ => pad a) := (hp.comp Computable.fst).to₂
    exact Partrec.optionCasesOn_right
      (Primrec.list_head?.to_comp.comp (Computable.fst.comp Computable.snd)) Computable.fst rr
  refine ⟨fun l => (tables l).bind (next l), Partrec.bind ht recNext, ?_⟩
  intro l hl dl sl
  have cl : C l := ⟨hl,dl,sl⟩
  obtain ⟨⟨B,T⟩, hv, nb, nt, size, sound, infTable, cover⟩ := tab l cl
  cases B with
  | nil =>
    refine ⟨l, Part.mem_bind hv (Part.mem_some l), hl, sl, by omega, ?_, Iff.rfl⟩
    refine ⟨fun i => i.nonempty, ?_⟩
    rintro ⟨u, hu⟩ fin
    exact List.not_mem_nil (cover fin u hu)
  | cons u us =>
    have pos : 0 < (u :: us).length + T.length := by simp
    obtain ⟨w, hw, ow, sw, dw, ⟨e⟩⟩ := model l (u :: us) T cl nb nt sound infTable pos
    have go : (Z l).Infinite → (Z w).Infinite := by
      intro i
      let R : Set (ℚ × ℚ) := {x | x ∈ u :: us}
      have fr : R.Finite := (u :: us).toFinset.finite_toSet.subset
        (fun _ h => List.mem_toFinset.mpr h)
      exact Set.infinite_coe_iff.mp (e.infinite_iff.mpr (Set.infinite_coe_iff.mpr (i.sdiff fr)))
    have back : (Z w).Nonempty → (Z l).Infinite := by
      rintro ⟨z, hz⟩ fin
      obtain ⟨a, ha, na⟩ := e ⟨z,hz⟩
      exact na (cover fin a ha)
    change (u :: us).length + T.length ≤ 16 at size
    exact ⟨w, Part.mem_bind hv hw, ow, sw, by omega,
      ⟨fun i => (go i).nonempty, back⟩, ⟨go, fun i => back i.nonempty⟩⟩
