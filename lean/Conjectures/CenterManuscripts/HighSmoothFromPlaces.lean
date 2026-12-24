import Mathlib

/- Taoyu Zhu, Hilbert's Tenth Problem in Two Variables over the Rationals,
   §5, commit 6a1c1f1dbf. Valuation formulation as in the Goldbach task,
   referencing AxiomMath/Mordell 5678849972. For each rational place use
   its unique residue map, extending evaluation by zero outside its ring. -/

theorem Conjectures.CenterManuscripts.HighSmoothFromPlaces : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let root := fun l (x y : K) => MvPolynomial.aeval ![x,y] (poly l) = 0; let regular := fun l (x y : K) => ∃ i : Fin 2, MvPolynomial.aeval ![x,y] (MvPolynomial.pderiv i (poly l)) ≠ 0; let smooth := fun l => ∀ x y, root l x y → regular l x y; let V := fun (F : Type) [Field F] [Algebra ℚ F] => {v : Subalgebra ℚ F // v ≠ ⊤ ∧ ∀ x : F, x ∈ v ∨ x⁻¹ ∈ v}; let R := fun (F : Type) [Field F] [Algebra ℚ F] => {v : V F | Nonempty (↥v.1 →ₐ[ℚ] ℚ)}; let genus := fun (F : Type) [Field F] [Algebra ℚ F] => let A := Submodule.span ℚ {f : V F → F | {v | f v ∉ v.1}.Finite}; let B := Submodule.span ℚ {f : V F → F | ∃ c : F, ∀ v, f v - c ∈ v.1}; Module.finrank ℚ (A ⧸ B.comap A.subtype); (∀ l, high l → smooth l → ∃ (F : Type) (_hF : Field F) (_hQ : Algebra ℚ F) (_hR : Algebra (RatFunc ℚ) F) (_hT : IsScalarTower ℚ (RatFunc ℚ) F) (_hD : FiniteDimensional (RatFunc ℚ) F), ∃ x y : F, (MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic ℚ x ∧ IsAlgebraic ℚ y)) ∧ (∀ u ∈ Z l, ∃ (w : V F) (f : ↥w.1 →ₐ[ℚ] ℚ) (hx : x ∈ w.1) (hy : y ∈ w.1), f ⟨x,hx⟩ = u.1 ∧ f ⟨y,hy⟩ = u.2)) → (∀ (F : Type) [Field F] [Algebra ℚ F], ∀ (w : V F) (f g : ↥w.1 →ₐ[ℚ] ℚ), f = g) → (∀ l, high l → ∀ (F : Type) [Field F] [Algebra ℚ F], ∀ x y : F, (MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic ℚ x ∧ IsAlgebraic ℚ y)) → (¬ (∃ (E : WeierstrassCurve (AlgebraicClosure ℚ)) (_e : E.IsElliptic), Nonempty (F →ₐ[ℚ] E.toAffine.FunctionField)))) → (∀ (F : Type) [Field F] [Algebra ℚ F] [Algebra (RatFunc ℚ) F] [IsScalarTower ℚ (RatFunc ℚ) F] [FiniteDimensional (RatFunc ℚ) F], (R F).Nonempty → genus F ≤ 1 → ∃ (E : WeierstrassCurve (AlgebraicClosure ℚ)) (_e : E.IsElliptic), Nonempty (F →ₐ[ℚ] E.toAffine.FunctionField)) → (∀ (F : Type) [Field F] [Algebra ℚ F] [Algebra (RatFunc ℚ) F] [IsScalarTower ℚ (RatFunc ℚ) F] [FiniteDimensional (RatFunc ℚ) F], 2 ≤ genus F → (R F).Finite) → (∀ l, high l → smooth l → (Z l).Finite)) := by
  classical
  intro poly Z high K root regular smooth V R genus model unique exclude low fin l hl hs
  obtain ⟨F,hF,hQ,hR,hT,hD,x,y,gen,cover⟩ := model l hl hs
  rcases (Z l).eq_empty_or_nonempty with he|⟨u,hu⟩
  · rw [he]
    exact Set.finite_empty
  obtain ⟨w,f,_⟩ := cover u hu
  have hr : (R F).Nonempty := ⟨w,⟨f⟩⟩
  have bound : 2 ≤ genus F := by
    by_contra! h
    exact exclude l hl F x y gen (low F hr (Nat.le_of_lt_succ h))
  haveI : Finite (R F) := (fin F bound).to_subtype
  let value (v : R F) (t : F) : ℚ :=
    if h : t ∈ v.val.val then (Classical.choice v.property) ⟨t,h⟩ else 0
  apply (Set.finite_range (fun v : R F => (value v x, value v y))).subset
  intro p hp
  obtain ⟨v,g,hx,hy,ex,ey⟩ := cover p hp
  let r : R F := ⟨v,⟨g⟩⟩
  have eq : Classical.choice r.property = g := unique F v _ g
  refine ⟨r,Prod.ext ?_ ?_⟩
  · change value r x = p.1
    unfold value
    rw [dif_pos hx, eq]
    exact ex
  · change value r y = p.2
    unfold value
    rw [dif_pos hy, eq]
    exact ey
