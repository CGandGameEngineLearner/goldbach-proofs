import Mathlib
import Conjectures.MathEncyclopedia.ExactRank28.Upper

open Polynomial WeierstrassCurve WeierstrassCurve.Affine NumberField

namespace Conjectures.MathEncyclopedia.ExactRank29

def elkies29 : WeierstrassCurve.Affine ℚ where
  a₁ := 1
  a₂ := 0
  a₃ := 0
  a₄ := -27006183241630922218434652145297453784768054621836357954737385
  a₆ := 55258058551342376475736699591118191821521067032535079608372404779149413277716173425636721497

def E : WeierstrassCurve.Affine ℚ where
  a₁ := 0
  a₂ := 1
  a₃ := 0
  a₄ := -432098931866094755494954434324759260556288873949381727275798160
  a₆ := 3536515747285912094447148773831564276577348290082245094935833905865562449773835099240750175808

instance instIsCharNeTwoNFE : E.IsCharNeTwoNF := ⟨rfl, rfl⟩

def discG : ℤ :=
  -14979598562350053325632715659537460639543131973168762423652738171683911971497925026310269418488827083384173887043955069394810737177072314630579756789101163814844893807358106706903040000000

theorem discr_f_E : E.f.discr = (discG : ℚ) := by
  rw [discr_f, show E.a₂ = 1 from rfl,
    show E.a₄ = -432098931866094755494954434324759260556288873949381727275798160 from rfl,
    show E.a₆ = 3536515747285912094447148773831564276577348290082245094935833905865562449773835099240750175808 from rfl]
  unfold discG
  norm_num

theorem isElliptic_E : E.IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  rw [E.Δ_eq_discr_f, discr_f_E]
  unfold discG
  norm_num

instance instIsEllipticE : E.IsElliptic := isElliptic_E

def modelChange : WeierstrassCurve.VariableChange ℚ := ⟨Units.mk0 2 (by norm_num), 0, 1, 0⟩

theorem modelChange_smul : modelChange • E = elkies29 := by
  ext <;>
    simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
      variableChange_a₆, modelChange, E, elkies29, Units.val_inv_eq_inv_val, Units.val_mk0] <;>
    norm_num

instance instIsEllipticElkies29 : elkies29.IsElliptic := by
  rw [← modelChange_smul]
  infer_instance

noncomputable def pointEquiv : elkies29.Point ≃+ E.Point :=
  (Point.equivOfEq modelChange_smul.symm).trans (Point.equivVariableChange E modelChange)

theorem finrank_elkies29_eq_finrank_E :
    Module.finrank ℤ elkies29.Point = Module.finrank ℤ E.Point :=
  pointEquiv.toIntLinearEquiv.finrank_eq

instance instIsAddFGPointE : IsAddFG E.Point := fg_point_of_numberField

instance instIsAddFGPointElkies29 : IsAddFG elkies29.Point := fg_point_of_numberField

noncomputable def gZ : Polynomial ℤ :=
  X ^ 3 + X ^ 2 - 432098931866094755494954434324759260556288873949381727275798160 * X
    + 3536515747285912094447148773831564276577348290082245094935833905865562449773835099240750175808

theorem gZ_monic : gZ.Monic := by
  unfold gZ
  monicity!

theorem f_eq_map : E.f = gZ.map (algebraMap ℤ ℚ) := by
  simp only [f, gZ, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_ofNat, show E.a₂ = 1 from rfl,
    show E.a₄ = -432098931866094755494954434324759260556288873949381727275798160 from rfl,
    show E.a₆ = 3536515747285912094447148773831564276577348290082245094935833905865562449773835099240750175808 from rfl,
    map_neg, C_ofNat, C_1]
  ring

private lemma no_root_mod_67 : ∀ x : ZMod 67, ¬ (x ^ 3 + x ^ 2 + 52 * x + 66 = 0) := by
  decide

theorem irreducible_f : Irreducible E.f := by
  have : Fact (Nat.Prime 67) := ⟨by norm_num⟩
  have key : gZ = (X ^ 3 + X ^ 2 + 52 * X + 66) +
      67 * (-6449237789046190380521707974996406873974460805214652645907436 * X
        + 52783817123670329767867892146739765322049974478839479028893043371127797757818434317026122026) := by
    unfold gZ
    ring
  have h67 : (67 : (ZMod 67)[X]) = 0 := by
    have : ((67 : ℕ) : (ZMod 67)[X]) = 0 := by
      rw [← Polynomial.C_eq_natCast, ZMod.natCast_self, C_0]
    exact_mod_cast this
  have hmod : gZ.map (Int.castRingHom (ZMod 67)) = X ^ 3 + X ^ 2 + 52 * X + 66 := by
    rw [key, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_ofNat, h67, zero_mul, add_zero]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_ofNat]
  have hirr : Irreducible (gZ.map (Int.castRingHom (ZMod 67))) := by
    rw [hmod]
    have hdeg : (X ^ 3 + X ^ 2 + 52 * X + 66 : (ZMod 67)[X]).natDegree = 3 := by
      compute_degree!
    refine irreducible_of_degree_le_three_of_not_isRoot ?_ fun x ↦ ?_
    · rw [hdeg]; decide
    · simp only [IsRoot.def, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]
      exact no_root_mod_67 x
  rw [f_eq_map]
  exact gZ_monic.irreducible_map_fraction_map_of_irreducible_map (Int.castRingHom (ZMod 67)) hirr

instance instFactIrreducible : Fact (Irreducible E.f) := ⟨irreducible_f⟩

abbrev K : Type := AdjoinRoot E.f

noncomputable abbrev θ : K := AdjoinRoot.root E.f

noncomputable section

instance instNumberFieldK : NumberField K := inferInstance

theorem finrank_K : Module.finrank ℚ K = 3 := by
  rw [AdjoinRoot.finrank_eq_natDegree E.f_ne_zero, natDegree_f]

theorem eval_f_ne_zero (x : ℚ) : E.f.eval x ≠ 0 :=
  irreducible_f.not_isRoot_of_natDegree_ne_one (by rw [natDegree_f (W := E)]; norm_num)

theorem aeval_θ_gZ : aeval θ gZ = 0 := by
  have h : eval₂ (AdjoinRoot.of E.f) θ (gZ.map (algebraMap ℤ ℚ)) = 0 := by
    rw [← f_eq_map]
    exact AdjoinRoot.eval₂_root E.f
  rw [eval₂_map] at h
  rw [aeval_def, RingHom.ext_int (algebraMap ℤ K) ((AdjoinRoot.of E.f).comp (algebraMap ℤ ℚ))]
  exact h

theorem θ_rel : θ ^ 3 + θ ^ 2 - 432098931866094755494954434324759260556288873949381727275798160 * θ
    + 3536515747285912094447148773831564276577348290082245094935833905865562449773835099240750175808 = 0 := by
  have h := aeval_θ_gZ
  simpa only [gZ, map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat] using h

theorem θ_cube : θ ^ 3 = -θ ^ 2 + 432098931866094755494954434324759260556288873949381727275798160 * θ
    - 3536515747285912094447148773831564276577348290082245094935833905865562449773835099240750175808 := by
  linear_combination θ_rel

theorem isIntegral_θ : IsIntegral ℤ θ :=
  ⟨gZ, gZ_monic, by rw [← aeval_def]; exact aeval_θ_gZ⟩

def θ' : 𝓞 K := ⟨θ, isIntegral_θ⟩

@[simp] theorem coe_θ' : (θ' : K) = θ := rfl

@[simp] theorem algebraMap_θ' : algebraMap (𝓞 K) K θ' = θ := rfl

theorem minpoly_θ : minpoly ℚ θ = E.f := by
  have h : minpoly ℚ θ = E.f * C E.f.leadingCoeff⁻¹ := AdjoinRoot.minpoly_root E.f_ne_zero
  rw [h, E.monic_f.leadingCoeff, inv_one, map_one, mul_one]

theorem minpoly_int_θ : minpoly ℤ θ = gZ := by
  have h : minpoly ℚ θ = (minpoly ℤ θ).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ isIntegral_θ
  have h2 : gZ.map (algebraMap ℤ ℚ) = (minpoly ℤ θ).map (algebraMap ℤ ℚ) :=
    f_eq_map.symm.trans (minpoly_θ.symm.trans h)
  exact (Polynomial.map_injective _ (algebraMap ℤ ℚ).injective_int h2).symm

theorem minpoly_θ' : minpoly ℤ θ' = gZ :=
  (RingOfIntegers.minpoly_coe θ').symm.trans minpoly_int_θ

theorem discr_powerBasis :
    Algebra.discr ℚ (AdjoinRoot.powerBasis E.f_ne_zero).basis = (discG : ℚ) := by
  have hder : (derivative E.f).natDegree = E.f.natDegree - 1 := by
    rw [natDegree_f]
    exact E.natDegree_derivative_f (by norm_num)
  exact (AdjoinRoot.discr_powerBasis_eq_discr E.monic_f hder).trans discr_f_E

theorem norm_algebraMap_add_mul_θ (A B : ℚ) :
    Algebra.norm ℚ (algebraMap ℚ K A + algebraMap ℚ K B * θ) =
      A ^ 3 - A ^ 2 * B + E.a₄ * A * B ^ 2 - E.a₆ * B ^ 3 := by
  by_cases hB : B = 0
  · subst hB
    rw [map_zero, zero_mul, add_zero, Algebra.norm_algebraMap, finrank_K]
    ring
  · have h1 : AdjoinRoot.mk E.f (C (-A / B) - X) = algebraMap ℚ K (-A / B) - θ := by
      rw [map_sub, AdjoinRoot.mk_X]
      rfl
    have key : algebraMap ℚ K A + algebraMap ℚ K B * θ =
        algebraMap ℚ K (-B) * AdjoinRoot.mk E.f (C (-A / B) - X) := by
      rw [h1, mul_sub, ← map_mul, show (-B) * (-A / B) = A by field_simp, map_neg]
      ring
    have hn : Algebra.norm ℚ (AdjoinRoot.mk E.f (C (-A / B) - X)) = E.f.eval (-A / B) :=
      E.norm_mk_C_sub_X (-A / B)
    rw [key, map_mul, Algebra.norm_algebraMap, finrank_K, hn]
    simp only [f, eval_add, eval_mul, eval_pow, eval_X, eval_C]
    rw [show E.a₂ = 1 from rfl]
    field_simp
    ring

theorem norm_ratCast_add_mul_θ (A B : ℚ) :
    Algebra.norm ℚ ((A : K) + (B : K) * θ) =
      A ^ 3 - A ^ 2 * B + E.a₄ * A * B ^ 2 - E.a₆ * B ^ 3 := by
  rw [← eq_ratCast (algebraMap ℚ K) A, ← eq_ratCast (algebraMap ℚ K) B]
  exact norm_algebraMap_add_mul_θ A B

theorem norm_intCast_add_mul_θ (A B : ℤ) :
    Algebra.norm ℚ ((A : K) + (B : K) * θ) =
      ((A ^ 3 - A ^ 2 * B - 432098931866094755494954434324759260556288873949381727275798160 * A * B ^ 2
        - 3536515747285912094447148773831564276577348290082245094935833905865562449773835099240750175808 * B ^ 3 : ℤ) : ℚ) := by
  have h := norm_ratCast_add_mul_θ A B
  rw [Rat.cast_intCast, Rat.cast_intCast] at h
  rw [h, show E.a₄ = -432098931866094755494954434324759260556288873949381727275798160 from rfl,
    show E.a₆ = 3536515747285912094447148773831564276577348290082245094935833905865562449773835099240750175808 from rfl]
  push_cast
  ring

theorem norm_θ' (A B : ℤ) :
    Algebra.norm ℤ ((A : 𝓞 K) + (B : 𝓞 K) * θ') =
      A ^ 3 - A ^ 2 * B - 432098931866094755494954434324759260556288873949381727275798160 * A * B ^ 2
        - 3536515747285912094447148773831564276577348290082245094935833905865562449773835099240750175808 * B ^ 3 := by
  apply Int.cast_injective (α := ℚ)
  rw [Algebra.coe_norm_int, ← norm_intCast_add_mul_θ]
  simp

end

end Conjectures.MathEncyclopedia.ExactRank29
