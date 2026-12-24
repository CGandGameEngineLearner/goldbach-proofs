import Mathlib

theorem Conjectures.CenterManuscripts.FieldPlaceSmoothTransfer : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let H := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let h : MvPolynomial (Fin 2) K := (p.map (fun t => MvPolynomial.C (val a t.1) * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum; h; let Abs := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (H a p)); let Sm := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => ∀ u ∈ Z a p, ∃ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (H a p)) ≠ 0; let Par := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let L := AlgebraicClosure K; let f := MvPolynomial.map (algebraMap K L) (H a p); ∃ x y : RatFunc L, MvPolynomial.aeval ![x,y] f = 0 ∧ ¬ (IsAlgebraic L x ∧ IsAlgebraic L y); let Hi := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let L := AlgebraicClosure K; let f := MvPolynomial.map (algebraMap K L) (H a p); ∀ E : WeierstrassCurve L, ∀ [e : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] f = 0 → IsAlgebraic L x ∧ IsAlgebraic L y; let V := fun (K F : Type) [Field K] [Field F] [Algebra K F] => {v : Subalgebra K F // v ≠ ⊤ ∧ ∀ x : F, x ∈ v ∨ x⁻¹ ∈ v}; let R := fun (K F : Type) [Field K] [Field F] [Algebra K F] => {v : V K F | Nonempty (↥v.1 →ₐ[K] K)}; let genus := fun (K F : Type) [Field K] [Field F] [Algebra K F] => let A := Submodule.span K {f : V K F → F | {v | f v ∉ v.1}.Finite}; let B := Submodule.span K {f : V K F → F | ∃ c : F, ∀ v, f v - c ∈ v.1}; Module.finrank K (A ⧸ B.comap A.subtype); (∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, Abs a p → Sm a p → ∃ (F : Type) (_hF : Field F) (_hK : Algebra K F) (_hR : Algebra (RatFunc K) F) (_hT : IsScalarTower K (RatFunc K) F) (_hD : FiniteDimensional (RatFunc K) F), ∃ x y : F, (MvPolynomial.aeval ![x,y] (H a p) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y)) ∧ (∀ u ∈ Z a p, ∃ (w : V K F) (f : ↥w.1 →ₐ[K] K) (hx : x ∈ w.1) (hy : y ∈ w.1), f ⟨x,hx⟩ = u.1 ∧ f ⟨y,hy⟩ = u.2)) → (∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FiniteDimensional (RatFunc K) F], (R K F).Nonempty → genus K F ≤ 1 → let L := AlgebraicClosure K; ∃ (E : WeierstrassCurve L) (_e : E.IsElliptic) (i : F →+* E.toAffine.FunctionField), ∀ z : K, i (algebraMap K F z) = algebraMap L E.toAffine.FunctionField (algebraMap K L z)) → (∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, Abs a p → Sm a p → Hi a p → ∀ (F : Type) [Field F] [Algebra K F] (x y : F), (MvPolynomial.aeval ![x,y] (H a p) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y)) → ¬ (let L := AlgebraicClosure K; ∃ (E : WeierstrassCurve L) (_e : E.IsElliptic) (i : F →+* E.toAffine.FunctionField), ∀ z : K, i (algebraMap K F z) = algebraMap L E.toAffine.FunctionField (algebraMap K L z))) → (∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FiniteDimensional (RatFunc K) F], 2 ≤ genus K F → (R K F).Finite) → (∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, Abs a p → Sm a p → Hi a p → (Z a p).Finite)) := by
  classical
  intro A P pol valid val Z H Abs Sm Par Hi V R genus model low high fin K _ _ a l hl p hp hs hh
  obtain ⟨F, hF, hK, hR, hT, hD, x, y, hxy, cover⟩ := model K a l hl p hp hs
  by_cases hn : (Z a p).Nonempty
  · obtain ⟨u, hu⟩ := hn
    obtain ⟨v,f,_,_,_,_⟩ := cover u hu
    have hgen : 2 ≤ genus K F := by
      by_contra! h
      exact high K a l hl p hp hs hh F x y hxy (low K F ⟨v, ⟨f⟩⟩ (by omega))
    have hfin := fin K F hgen
    choose w g hx hy hg using fun t : Z a p => cover t.1 t.2
    have uniq (v : V K F) (f g : ↥v.1 →ₐ[K] K) (z : ↥v.1) : f z = g z := by
      let W : ValuationSubring F := ⟨v.1.toSubring, v.2.2⟩
      let : IsLocalRing ↥v.1 := W.isLocalRing
      have hk (e : ↥v.1 →ₐ[K] K) : RingHom.ker e.toRingHom = IsLocalRing.maximalIdeal ↥v.1 :=
        IsLocalRing.ker_eq_maximalIdeal _ (fun k => ⟨algebraMap K _ k, e.commutes k⟩)
      have hz : z - algebraMap K _ (g z) ∈ RingHom.ker f.toRingHom := by
        rw [hk f, ← hk g, RingHom.mem_ker]
        change g _ = 0
        simp
      rw [RingHom.mem_ker] at hz
      change f _ = 0 at hz
      simpa [sub_eq_zero] using hz
    have same (v v' : V K F) (he : v = v') (f : ↥v.1 →ₐ[K] K) (g : ↥v'.1 →ₐ[K] K)
        (z : F) (hz : z ∈ v.1) (hz' : z ∈ v'.1) : f ⟨z,hz⟩ = g ⟨z,hz'⟩ := by
      subst v'
      exact uniq _ _ _ _
    have inj : Function.Injective w := by
      intro s t he
      apply Subtype.ext
      refine Prod.ext ?_ ?_
      · rw [← (hg s).1, ← (hg t).1]
        exact same _ _ he _ _ _ _ _
      · rw [← (hg s).2, ← (hg t).2]
        exact same _ _ he _ _ _ _ _
    have := hfin.to_subtype
    exact Set.finite_coe_iff.mp (Finite.of_injective (fun t => (⟨w t, ⟨g t⟩⟩ : R K F))
      (fun _ _ e => inj (congrArg Subtype.val e)))
  · rw [Set.not_nonempty_iff_eq_empty.mp hn]
    exact Set.finite_empty
