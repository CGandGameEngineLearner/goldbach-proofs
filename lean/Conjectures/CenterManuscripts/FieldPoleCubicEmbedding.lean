import Mathlib
import Conjectures.CenterManuscripts.PlaneHighDecision.ModelMap

open Conjectures.CenterManuscripts.PlaneHighAux
open WeierstrassCurve Polynomial

namespace CubicOver

variable {K F : Type} [Field K] [Field F] [Algebra K F]

/-- Constants may be extended after the embedding has been constructed. -/
theorem push (L : Type) [Field L] [Algebra K L]
    (E : WeierstrassCurve K) (f : F →ₐ[K] E.toAffine.FunctionField) :
    let E' := (E.map (algebraMap K L)).toAffine
    ∃ g : F →+* E'.FunctionField, ∀ z : K,
      g (algebraMap K F z) = algebraMap L E'.FunctionField (algebraMap K L z) := by
  let A := E.toAffine
  let B := (E.map (algebraMap K L)).toAffine
  let h : A.CoordinateRing →+* B.CoordinateRing := Affine.CoordinateRing.map A (algebraMap K L)
  have hi : Function.Injective h :=
    Affine.CoordinateRing.map_injective (algebraMap K L).injective
  let H : A.FunctionField →+* B.FunctionField := IsFractionRing.map hi
  refine ⟨H.comp f.toRingHom, fun z => ?_⟩
  change H (f (algebraMap K F z)) = algebraMap L B.FunctionField (algebraMap K L z)
  rw [f.commutes, IsScalarTower.algebraMap_apply K A.CoordinateRing A.FunctionField,
    IsScalarTower.algebraMap_apply L B.CoordinateRing B.FunctionField]
  unfold H
  rw [IsFractionRing.map, IsLocalization.map_eq]
  congr 1
  change h (AdjoinRoot.of _ (C z)) = AdjoinRoot.of _ (C _)
  simp [h, Affine.CoordinateRing.map, AdjoinRoot.lift_of]
  rfl

variable [CharZero K]

/-- A rational coordinate embeds into the first coordinate of a smooth cubic. -/
theorem line (t : F) (ht : Transcendental K t)
    (gen : IntermediateField.adjoin K ({t} : Set F) = ⊤) :
    ∃ (E : WeierstrassCurve K) (_ : E.IsElliptic), Nonempty (F →ₐ[K] E.toAffine.FunctionField) := by
  let E : WeierstrassCurve K := ⟨0,0,0,0,1⟩
  have he : E.IsElliptic := by
    refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
    norm_num [E, Δ, b₂, b₄, b₆, b₈]
  let g : RatFunc K →ₐ[K] E.toAffine.FunctionField :=
    IsFractionRing.liftAlgHom (transcendental_iff_injective.mp (trU E.toAffine))
  let j : RatFunc K ≃ₐ[K] F := (RatFunc.algEquivOfTranscendental t ht).trans
    ((IntermediateField.equivOfEq gen).trans IntermediateField.topEquiv)
  exact ⟨E,he,⟨g.comp j.symm.toAlgHom⟩⟩

/-- A short equation with vanishing discriminant has a rational parameter at
its multiple root. In the smooth case use the generic point directly. -/
theorem short (x y : F) (p q : K) (ht : Transcendental K x)
    (he : y^2 = x^3 + algebraMap K F p*x + algebraMap K F q)
    (gen : ∀ S : IntermediateField K F, x ∈ S → y ∈ S → S = ⊤) :
    ∃ (E : WeierstrassCurve K) (_ : E.IsElliptic), Nonempty (F →ₐ[K] E.toAffine.FunctionField) := by
  by_cases hs : 4*p^3 + 27*q^2 = 0
  · obtain ⟨r,rfl,rfl⟩ := SimplePole.double_root p q hs
    let a := algebraMap K F r
    have ha : IsAlgebraic K a := isAlgebraic_algebraMap r
    have ne : x - a ≠ 0 := sub_ne_zero.mpr fun h => ht (h.symm ▸ ha)
    let t := y / (x-a)
    have hx : x = t^2 - 2*a := by
      dsimp [t]
      field_simp
      simp only [map_mul,map_neg,map_ofNat,map_pow] at he
      dsimp [a]
      linear_combination -he
    have htr : Transcendental K t := by
      intro h
      apply ht
      rw [hx, two_mul]
      exact (h.pow 2).sub (ha.add ha)
    apply line t htr
    let S := IntermediateField.adjoin K ({t} : Set F)
    have m := IntermediateField.mem_adjoin_simple_self K t
    have b : a ∈ S := S.algebraMap_mem r
    have xm : x ∈ S := by rw [hx,two_mul];exact S.sub_mem (pow_mem m 2) (S.add_mem b b)
    exact gen S xm (by rw [show y = t * (x-a) from (div_mul_cancel₀ _ ne).symm]
                       exact S.mul_mem m (S.sub_mem xm b))
  let E : WeierstrassCurve K := ⟨0,0,0,p,q⟩
  have he' : E.IsElliptic := by
    refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
    have eq : E.Δ = -16 * (4*p^3 + 27*q^2) := by
      simp only [E, Δ, b₂, b₄, b₆, b₈]
      ring
    exact eq.symm ▸ mul_ne_zero (by norm_num) hs
  obtain ⟨f,_⟩ := inverse_model E.toAffine x y ht (by
    simp only [E, Affine.polynomial, eval₂_sub, eval₂_add, eval₂_pow, eval₂_mul,
      eval₂_C, eval₂_X, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_add, map_mul,
      map_pow, aeval_X, aeval_C, map_zero, zero_mul, add_zero, sub_eq_zero]
    exact he) gen
  exact ⟨E,he',⟨f⟩⟩

end CubicOver

theorem Conjectures.CenterManuscripts.FieldPoleCubicEmbedding : (by
  classical
  exact let V := fun (K F : Type) [Field K] [Field F] [Algebra K F] => {v : Subalgebra K F // v ≠ ⊤ ∧ ∀ x : F, x ∈ v ∨ x⁻¹ ∈ v}; let R := fun (K F : Type) [Field K] [Field F] [Algebra K F] => {v : V K F | Nonempty (↥v.1 →ₐ[K] K)}; let genus := fun (K F : Type) [Field K] [Field F] [Algebra K F] => let A := Submodule.span K {f : V K F → F | {v | f v ∉ v.1}.Finite}; let B := Submodule.span K {f : V K F → F | ∃ c : F, ∀ v, f v - c ∈ v.1}; Module.finrank K (A ⧸ B.comap A.subtype); ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FiniteDimensional (RatFunc K) F], ∀ x y : F, (Transcendental K x ∧ (∀ z : F, ∃ p q r : Polynomial K, Polynomial.aeval x r ≠ 0 ∧ z * Polynomial.aeval x r = Polynomial.aeval x p + Polynomial.aeval x q * y) ∧ ∃ a b c d e : K, y^2 + algebraMap K F a*x*y + algebraMap K F b*y = x^3 + algebraMap K F c*x^2 + algebraMap K F d*x + algebraMap K F e) → let L := AlgebraicClosure K; ∃ (E : WeierstrassCurve L) (_e : E.IsElliptic) (i : F →+* E.toAffine.FunctionField), ∀ z : K, i (algebraMap K F z) = algebraMap L E.toAffine.FunctionField (algebraMap K L z)) := by
  intro P R g K F _ _ _ _ _ _ _ x y h
  obtain ⟨hx, span, a, b, c, d, e, eq⟩ := h
  letI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let h := c + a^2/4
  let j := d + a*b/2
  let k := e + b^2/4
  let p := j - h^2/3
  let q := k - h*j/3 + 2*h^3/27
  let f := algebraMap K F
  let u := x + f (h/3)
  let v := y + f (a/2)*x + f (b/2)
  have eu : x = u - f (h/3) := (add_sub_cancel_right _ _).symm
  have hu : Transcendental K u := by
    intro t
    exact hx (eu.symm ▸ t.sub (isAlgebraic_algebraMap (h/3)))
  have hv : v^2 = u^3 + f p*u + f q := by
    simp only [p,q,k,j,v,u,h,f,map_add,map_sub,map_mul,map_pow,map_div₀,map_ofNat]
    linear_combination eq
  have gen (S : IntermediateField K F) (hu : u ∈ S) (hv : v ∈ S) : S = ⊤ := by
    have xm : x ∈ S := by rw [eu]; exact S.sub_mem hu (S.algebraMap_mem _)
    have ym : y ∈ S := by
      rw [show y = v - f (b/2) - f (a/2)*x by unfold v;ring]
      exact S.sub_mem (S.sub_mem hv (S.algebraMap_mem _)) (S.mul_mem (S.algebraMap_mem _) xm)
    have pm (s : K[X]) : aeval x s ∈ S := by
      have le : Algebra.adjoin K ({x} : Set F) ≤ S.toSubalgebra :=
        Algebra.adjoin_le (Set.singleton_subset_iff.mpr xm)
      rw [Algebra.adjoin_singleton_eq_range_aeval] at le
      exact le ⟨s,rfl⟩
    apply top_unique
    intro z _
    obtain ⟨l,m,n,hne,he⟩ := span z
    rw [(eq_div_iff hne).mpr he]
    exact S.div_mem (S.add_mem (pm l) (S.mul_mem (pm m) ym)) (pm n)
  obtain ⟨E,hE,⟨i⟩⟩ := CubicOver.short u v p q hu hv gen
  let L := AlgebraicClosure K
  refine ⟨E.map (algebraMap K L), ?_, CubicOver.push L E i⟩
  exact ⟨by rw [WeierstrassCurve.map_Δ]; exact hE.isUnit.map _⟩
