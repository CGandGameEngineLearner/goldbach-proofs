import Mathlib

open Polynomial WeierstrassCurve

private abbrev shortModel {k : Type} [Field k] (a b : k) : WeierstrassCurve k :=
  ⟨0, 0, 0, a, b⟩

private lemma shortLift (a b : ℚ) {F : Type} [Field F] [Algebra ℚ F] (x y : F)
    (ht : Transcendental ℚ x)
    (he : y^2 = x^3 + algebraMap ℚ F a*x + algebraMap ℚ F b) :
    ∃ f : (shortModel a b).toAffine.FunctionField →ₐ[ℚ] F, x ∈ f.fieldRange ∧ y ∈ f.fieldRange := by
  let W := (shortModel a b).toAffine
  let R := W.CoordinateRing
  have hp : W.polynomial.eval₂ (aeval (R := ℚ) x).toRingHom y = 0 := by
    simp [W, Affine.polynomial, eval₂_add, eval₂_mul, eval₂_sub, eval₂_pow, he]
  let g : R →ₐ[ℚ] F := AdjoinRoot.liftAlgHom _ (aeval x) y hp
  have hg (p : ℚ[X]) : g (algebraMap ℚ[X] R p) = aeval x p :=
    AdjoinRoot.liftAlgHom_of _ _ _ _ _
  have hi : Function.Injective g := by
    let : Module.Finite ℚ[X] R := Module.Finite.of_basis (Affine.CoordinateRing.basis W)
    let : Algebra.IsIntegral ℚ[X] R := Algebra.IsIntegral.of_finite _ _
    rw [injective_iff_map_eq_zero]
    intro z hz
    by_contra hne
    obtain ⟨p,hp0,q,hq⟩ := (Algebra.IsIntegral.isIntegral (R := ℚ[X]) z).isAlgebraic.exists_ne_zero_dvd
      (mem_nonZeroDivisors_of_ne_zero hne)
    apply hp0
    apply transcendental_iff_injective.mp ht
    rw [← hg, hq, map_mul, hz, zero_mul, map_zero]
  let f : W.FunctionField →ₐ[ℚ] F := IsFractionRing.liftAlgHom hi
  have hl (p : R) : f (algebraMap R W.FunctionField p) = g p :=
    IsFractionRing.lift_algebraMap (g := g.toRingHom) hi p
  refine ⟨f, ⟨algebraMap R W.FunctionField (algebraMap ℚ[X] R X), ?_⟩,
             ⟨algebraMap R W.FunctionField (AdjoinRoot.root W.polynomial), ?_⟩⟩
  · exact (hl _).trans ((hg _).trans (aeval_X x))
  · exact (hl _).trans (AdjoinRoot.liftAlgHom_root _ _ _ _)

private lemma universalPt {k : Type} [Field k] (a b : k) :
    let E := (shortModel a b).toAffine
    ∃ x y : E.FunctionField, Transcendental k x ∧
        y^2 = x^3 + algebraMap k E.FunctionField a*x + algebraMap k E.FunctionField b := by
  intro W
  let R := W.CoordinateRing
  let x := algebraMap k[X] R Polynomial.X
  let y : R := AdjoinRoot.root W.polynomial
  have ht : Transcendental k x := by
    apply transcendental_iff_injective.mpr
    have eq : ⇑(aeval (R := k) x) = ⇑(algebraMap k[X] R) := by
      funext p
      unfold x
      rw [aeval_algebraMap_apply, aeval_X_left]
      rfl
    rw [eq]
    exact FaithfulSMul.algebraMap_injective _ _
  have he : y^2 = x^3 + algebraMap k R a * x + algebraMap k R b := by
    have h := AdjoinRoot.mk_self (f := W.polynomial)
    change y^2 = (AdjoinRoot.of W.polynomial X)^3 + AdjoinRoot.of W.polynomial (C a) *
        AdjoinRoot.of W.polynomial X + AdjoinRoot.of W.polynomial (C b)
    apply sub_eq_zero.mp
    change AdjoinRoot.mk W.polynomial
      (X^2 + C (C (0 : k) * X + C (0 : k)) * X - C (X^3 + C (0 : k) * X^2 + C a * X + C b)) = 0 at h
    rw [map_sub, map_add, map_pow, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_C] at h
    simp only [map_zero, zero_mul, add_zero, map_add, map_mul, map_pow] at h
    exact h
  refine ⟨algebraMap R W.FunctionField x, algebraMap R W.FunctionField y, ?_, ?_⟩
  · apply transcendental_iff_injective.mpr
    intro p q h
    rw [aeval_algebraMap_apply W.FunctionField x p, aeval_algebraMap_apply W.FunctionField x q] at h
    exact transcendental_iff_injective.mp ht (IsFractionRing.injective R W.FunctionField h)
  · simpa only [map_pow, map_add, map_mul, ← IsScalarTower.algebraMap_apply]
      using congrArg (algebraMap R W.FunctionField) he

private lemma model_delta {k : Type} [Field k] (a b : k) :
    (shortModel a b).Δ = -16 * (4*a^3 + 27*b^2) := by
  simp [Δ, b₂, b₄, b₆, b₈]
  ring

private lemma doubleRoot {k : Type} [Field k] [CharZero k]
    (a b : k) (h : 4*a^3+27*b^2 = 0) :
    ∃ r : k, a = -3*r^2 ∧ b = 2*r^3 := by
  by_cases ha : a = 0
  · subst a
    have hb : b = 0 := by
      have : b^2 = 0 := by linear_combination h / 27
      simpa using this
    exact ⟨0, by ring, by rw [hb]; ring⟩
  let r := -3*b/(2*a)
  have hr : a = -3*r^2 := by
    unfold r
    field_simp
    linear_combination h
  refine ⟨r,hr,?_⟩
  have hh : 2*a*r = -3*b := by unfold r; field_simp
  linear_combination hh/3 - (2*r/3)*hr

private lemma shortTarget {k : Type} [Field k] [CharZero k] (a b : k) :
    ∃ (E : WeierstrassCurve k) (_ : E.IsElliptic) (x y : E.toAffine.FunctionField),
      Transcendental k x ∧ y^2 = x^3 + algebraMap k E.toAffine.FunctionField a*x +
                                  algebraMap k E.toAffine.FunctionField b := by
  by_cases h : 4*a^3+27*b^2 = 0
  · obtain ⟨r,rfl,rfl⟩ := doubleRoot a b h
    let E := shortModel (1 : k) 0
    have hE : E.IsElliptic := by
      rw [isElliptic_iff, isUnit_iff_ne_zero, model_delta]
      norm_num
    obtain ⟨t,_,ht,_⟩ := universalPt (1 : k) 0
    let z := algebraMap k E.toAffine.FunctionField r
    refine ⟨E,hE,t^2 - 2*z,t*(t^2 - 3*z),?_,?_⟩
    · intro ha
      apply ht
      apply IsAlgebraic.of_pow (n := 2) (by norm_num)
      have hz : IsAlgebraic k (2*z) := by
        simpa only [map_mul,map_ofNat] using
          (isAlgebraic_algebraMap (A := E.toAffine.FunctionField) (2*r))
      simpa only [sub_add_cancel] using ha.add hz
    · simp only [map_mul, map_pow, map_neg, map_ofNat, z]
      ring
  · have hE : (shortModel a b).IsElliptic := by
      rw [isElliptic_iff, isUnit_iff_ne_zero, model_delta]
      exact mul_ne_zero (by norm_num) h
    exact ⟨_,hE,universalPt a b⟩

private lemma targetEmbedding (a b : ℚ) :
    ∃ (E : WeierstrassCurve (AlgebraicClosure ℚ)) (_ : E.IsElliptic),
      Nonempty ((shortModel a b).toAffine.FunctionField →ₐ[ℚ] E.toAffine.FunctionField) := by
  let K := AlgebraicClosure ℚ
  obtain ⟨E,hE,x,y,hx,he⟩ := shortTarget (algebraMap ℚ K a) (algebraMap ℚ K b)
  rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at he
  obtain ⟨f,_⟩ := shortLift a b x y (Transcendental.of_tower_top ℚ hx) he
  exact ⟨E,hE,⟨f⟩⟩

set_option maxHeartbeats 1300000 in
theorem Conjectures.CenterManuscripts.PlaceCubicFieldEmbedding : (by
  classical
  exact let V := fun (F : Type) [Field F] [Algebra ℚ F] => {v : Subalgebra ℚ F // v ≠ ⊤ ∧ ∀ x : F, x ∈ v ∨ x⁻¹ ∈ v}; let R := fun (F : Type) [Field F] [Algebra ℚ F] => {v : V F | Nonempty (↥v.1 →ₐ[ℚ] ℚ)}; let genus := fun (F : Type) [Field F] [Algebra ℚ F] => let A := Submodule.span ℚ {f : V F → F | {v | f v ∉ v.1}.Finite}; let B := Submodule.span ℚ {f : V F → F | ∃ c : F, ∀ v, f v - c ∈ v.1}; Module.finrank ℚ (A ⧸ B.comap A.subtype); ∀ (F : Type) [Field F] [Algebra ℚ F] [Algebra (RatFunc ℚ) F] [IsScalarTower ℚ (RatFunc ℚ) F] [FiniteDimensional (RatFunc ℚ) F], ∀ x y : F, (Transcendental ℚ x ∧ IntermediateField.adjoin ℚ ({x,y} : Set F) = ⊤ ∧ ∃ a b c d e : ℚ, y^2 + a*x*y + b*y = x^3 + c*x^2 + d*x + e) → ∃ (E : WeierstrassCurve (AlgebraicClosure ℚ)) (_e : E.IsElliptic), Nonempty (F →ₐ[ℚ] E.toAffine.FunctionField)) := by

  classical
  intro V R genus F _ _ _ _ _ x y h
  obtain ⟨ht,hgen,a,b,c,d,e,he⟩ := h
  let : CharZero F := algebraRat.charZero F
  let s := (c+a^2/4)/3
  let A := d+a*b/2-3*s^2
  let B := e+b^2/4-s^3-A*s
  let u := x+algebraMap ℚ F s
  let v := y+((a:F)*x+b)/2
  have hu : Transcendental ℚ u := by
    intro ha
    apply ht
    simpa only [u,add_sub_cancel_right] using ha.sub (isAlgebraic_algebraMap (A := F) s)
  have hv : v^2 = u^3 + algebraMap ℚ F A*u + algebraMap ℚ F B := by
    simp only [u,v,A,B,s,map_add,map_sub,map_mul,map_div₀,map_pow,map_ofNat,eq_ratCast]
    linear_combination he
  obtain ⟨f,hfu,hfv⟩ := shortLift A B u v hu hv
  have hfx : x ∈ f.fieldRange := by
    simpa only [u,add_sub_cancel_right] using f.fieldRange.sub_mem hfu (f.fieldRange.algebraMap_mem s)
  have hfy : y ∈ f.fieldRange := by
    have hm (z : ℚ) : (z : F) ∈ f.fieldRange := by
      simp
    have hh : ((a:F)*x+b)/2 ∈ f.fieldRange := f.fieldRange.div_mem
      (f.fieldRange.add_mem (f.fieldRange.mul_mem (hm a) hfx) (hm b))
      (by simp)
    simpa only [v,add_sub_cancel_right] using f.fieldRange.sub_mem hfv hh
  have hf : Function.Surjective f := by
    apply AlgHom.fieldRange_eq_top.mp
    apply top_unique
    rw [← hgen]
    apply IntermediateField.adjoin_le_iff.mpr
    rintro z (rfl|hz)
    · exact hfx
    · exact (Set.mem_singleton_iff.mp hz).symm ▸ hfy
  obtain ⟨E,hE,⟨g⟩⟩ := targetEmbedding A B
  exact ⟨E,hE,⟨g.comp (AlgEquiv.ofBijective f ⟨f.injective,hf⟩).symm.toAlgHom⟩⟩
