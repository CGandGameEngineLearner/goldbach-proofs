import Conjectures.Liuxiv.FunctionFieldLocalSquares
noncomputable section
namespace Liuxiv.FunctionFieldCoefficientField
open Polynomial IsLocalRing

section Local

variable {R : Type*} [CommRing R] [IsLocalRing R]
    [HenselianRing R (maximalIdeal R)] [Finite (ResidueField R)]

omit [HenselianRing R (maximalIdeal R)] in
theorem large : 1 < Nat.card (ResidueField R) := by
  let _ := Fintype.ofFinite (ResidueField R)
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card

theorem lift_fixed (a : ResidueField R) :
    ∃ x : R, x ^ Nat.card (ResidueField R) = x ∧ residue R x = a := by
  let _ := Fintype.ofFinite (ResidueField R)
  obtain ⟨y, hy⟩ := residue_surjective (R := R) a
  let q := Nat.card (ResidueField R)
  let f : R[X] := X ^ q - X
  have hm : f.Monic := by
    apply monic_X_pow_sub
    rw [degree_X]
    exact_mod_cast (large (R := R))
  have hf : f.eval y ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff]
    simp [f, q, Nat.card_eq_fintype_card, FiniteField.pow_card]
  have hd : IsUnit (Ideal.Quotient.mk (maximalIdeal R) (f.derivative.eval y)) := by
    change IsUnit (residue R (f.derivative.eval y))
    simp [f, q, derivative_X_pow, Nat.card_eq_fintype_card]
  obtain ⟨x, hx, he⟩ := HenselianRing.is_henselian f hm y hf hd
  rw [← residue_eq_zero_iff, map_sub, sub_eq_zero, hy] at he
  exact ⟨x, by simpa [IsRoot, f, q, sub_eq_zero] using hx, he⟩

omit [HenselianRing R (maximalIdeal R)] in
theorem fixed_zero (x : R) (hx : x ^ Nat.card (ResidueField R) = x) (h0 : residue R x = 0) :
    x = 0 := by
  let q := Nat.card (ResidueField R)
  have hq : 1 < q := large
  have hu : IsUnit (x ^ (q-1) - 1) := by
    rw [← residue_ne_zero_iff_isUnit, map_sub, map_one, map_pow, h0, zero_pow (by omega)]
    simp
  apply hu.mul_right_inj.mp
  rw [mul_zero, sub_mul, one_mul, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ q)]
  exact sub_eq_zero.mpr hx

variable (he : ringChar R = ringChar (ResidueField R))

omit [HenselianRing R (maximalIdeal R)] in
include he in
theorem add_power (x y : R) : (x+y) ^ Nat.card (ResidueField R) =
    x ^ Nat.card (ResidueField R) + y ^ Nat.card (ResidueField R) := by
  let _ := Fintype.ofFinite (ResidueField R)
  obtain ⟨n, hp, hn⟩ := FiniteField.card (ResidueField R) (ringChar (ResidueField R))
  have : Fact (ringChar R).Prime := ⟨he.symm ▸ hp⟩
  rw [Nat.card_eq_fintype_card, hn, ← he]
  exact add_pow_char_pow x y _ _

omit [HenselianRing R (maximalIdeal R)] in
include he in
theorem fixed_ext (x y : R) (hx : x ^ Nat.card (ResidueField R) = x)
    (hy : y ^ Nat.card (ResidueField R) = y) (hc : residue R x = residue R y) :
    x = y := by
  apply sub_eq_zero.mp
  apply fixed_zero
  · apply add_right_cancel (b := y)
    conv_lhs => rhs; rw [← hy]
    rw [← add_power he, sub_add_cancel, hx]
  · rw [map_sub, hc, sub_self]

def fixedLift (a : ResidueField R) : R :=
  (lift_fixed a).choose

theorem fixedLift_pow (a : ResidueField R) :
    fixedLift a ^ Nat.card (ResidueField R) = fixedLift a := (lift_fixed a).choose_spec.1

theorem residue_fixedLift (a : ResidueField R) : residue R (fixedLift a) = a := (lift_fixed a).choose_spec.2

include he in
theorem fixed_iff (x : R) :
    x ^ Nat.card (ResidueField R) = x ↔ fixedLift (residue R x) = x := by
  constructor
  · exact fun hx => fixed_ext he _ _ (fixedLift_pow _) hx (residue_fixedLift _)
  · intro hx
    exact hx ▸ fixedLift_pow (residue R x)

def sectionHom (he : ringChar R = ringChar (ResidueField R)) : ResidueField R →+* R where
  toFun := fixedLift
  map_zero' := fixed_zero _ (fixedLift_pow _) (residue_fixedLift _)
  map_one' := fixed_ext he _ _ (fixedLift_pow _) (one_pow _) (by rw [residue_fixedLift,map_one])
  map_add' a b := fixed_ext he _ _ (fixedLift_pow _)
    (by rw [add_power he,fixedLift_pow,fixedLift_pow])
    (by rw [map_add,residue_fixedLift,residue_fixedLift,residue_fixedLift])
  map_mul' a b := fixed_ext he _ _ (fixedLift_pow _)
    (by rw [mul_pow,fixedLift_pow,fixedLift_pow])
    (by rw [map_mul,residue_fixedLift,residue_fixedLift,residue_fixedLift])

theorem section_residue (a : ResidueField R) :
    residue R (sectionHom he a) = a := residue_fixedLift a

theorem section_range (x : R) :
    x ∈ (sectionHom he).range ↔ x ^ Nat.card (ResidueField R) = x := by
  constructor
  · rintro ⟨a, rfl⟩
    exact fixedLift_pow a
  · exact fun hx => ⟨residue R x, (fixed_iff he x).mp hx⟩

theorem section_unique (s : ResidueField R →+* R)
    (hs : ∀ a, residue R (s a) = a) : s = sectionHom he := by
  let _ := Fintype.ofFinite (ResidueField R)
  apply RingHom.ext
  intro a
  apply fixed_ext he
  · rw [← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]
  · exact fixedLift_pow a
  · rw [hs, section_residue]

variable (k : Type*) [Field k] [Algebra k R]

omit [HenselianRing R (maximalIdeal R)] [Finite (ResidueField R)] in
include k in
theorem equal_char : ringChar R = ringChar (ResidueField R) :=
  (Algebra.ringChar_eq k R).symm.trans (Algebra.ringChar_eq k (ResidueField R))

omit [HenselianRing R (maximalIdeal R)] in
theorem fixed_constants (a : k) :
    algebraMap k R a ^ Nat.card (ResidueField R) = algebraMap k R a := by
  let _ := Fintype.ofFinite (ResidueField R)
  rw [← map_pow]
  apply congrArg (algebraMap k R)
  apply (algebraMap k (ResidueField R)).injective
  rw [map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]

theorem section_algebra (a : k) :
    sectionHom he (algebraMap k (ResidueField R) a) = algebraMap k R a := by
  apply fixed_ext he
  · exact fixedLift_pow _
  · exact fixed_constants k a
  · rw [section_residue]; rfl

def algebraSection : ResidueField R →ₐ[k] R where
  __ := sectionHom (equal_char (R := R) k)
  commutes' := section_algebra _ k

theorem diff_iff (x : R) (a : ResidueField R) :
    residue R x = a ↔ x - sectionHom he a ∈ maximalIdeal R := by
  rw [← residue_eq_zero_iff, map_sub, section_residue, sub_eq_zero]

end Local

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]
    (h : IsGlobalFunctionField k F) (v : GlobalFunctionFieldPlace k F)

def integers (h : IsGlobalFunctionField k F) (v : GlobalFunctionFieldPlace k F) : v.localResidueField →ₐ[k] v.localIntegers := by
  have := v.localResidueField_finite h
  have := FunctionFieldLocalSquares.complete_at h v
  exact algebraSection k

theorem reduction (a : v.localResidueField) :
    residue v.localIntegers (integers h v a) = a := by
  have := v.localResidueField_finite h
  have := FunctionFieldLocalSquares.complete_at h v
  exact residue_fixedLift a

def embed (h : IsGlobalFunctionField k F) (v : GlobalFunctionFieldPlace k F) : v.localResidueField →+* v.localField :=
  v.localIntegers.subtype.comp (integers h v).toRingHom

theorem embed_apply (a : v.localResidueField) :
    embed h v a = (integers h v a).val := rfl

theorem embed_constant (a : k) :
    embed h v (algebraMap k v.localResidueField a) =
      algebraMap F v.localField (algebraMap k F a) := by
  rw [embed_apply, AlgHom.commutes]
  rfl

theorem embed_integral (a : v.localResidueField) : embed h v a ∈ v.localIntegers := (integers h v a).property

theorem embed_injective : Function.Injective (embed h v) := (embed h v).injective

theorem embed_pow (a : v.localResidueField) :
    embed h v a ^ Nat.card v.localResidueField = embed h v a := by
  have := v.localResidueField_finite h
  let _ := Fintype.ofFinite v.localResidueField
  rw [← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]

theorem reduce_iff (x : v.localIntegers) (a : v.localResidueField) :
    residue v.localIntegers x = a ↔ x - integers h v a ∈ maximalIdeal v.localIntegers := by
  have := v.localResidueField_finite h
  have := FunctionFieldLocalSquares.complete_at h v
  exact diff_iff (equal_char (R := v.localIntegers) k) x a

theorem unique_lift (x : v.localIntegers) (hx : x ^ Nat.card v.localResidueField = x) :
    integers h v (residue v.localIntegers x) = x := by
  have := v.localResidueField_finite h
  have := FunctionFieldLocalSquares.complete_at h v
  exact (fixed_iff (equal_char (R := v.localIntegers) k) x).mp hx

theorem unique_section (s : v.localResidueField →+* v.localIntegers)
    (hs : ∀ a, residue v.localIntegers (s a) = a) : s = (integers h v).toRingHom := by
  have := v.localResidueField_finite h
  have := FunctionFieldLocalSquares.complete_at h v
  exact section_unique (equal_char (R := v.localIntegers) k) s hs

theorem order_zero (a : v.localResidueFieldˣ) :
    FunctionFieldIdeleDivisor.ordAt h v (Units.map (embed h v).toMonoidHom a) = 0 := by
  apply (FunctionFieldIdeleDivisor.ordAt_eq_zero_iff h v _).mpr
  exact ⟨embed_integral h v a.val, embed_integral h v a.inv⟩

theorem divide_fixed (a : v.localResidueField) (ha : a ≠ 0) (x : v.localField) :
    embed h v a * x ∈ v.localIntegers ↔ x ∈ v.localIntegers := by
  constructor
  · intro hx
    have ht := v.localIntegers.mul_mem (embed_integral h v a⁻¹) hx
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul] at ht
  · exact fun hx => v.localIntegers.mul_mem (embed_integral h v a) hx

theorem split (x : v.localIntegers) :
    ∃! p : v.localResidueField × maximalIdeal v.localIntegers,
      x = integers h v p.1 + p.2.val := by
  let a := residue v.localIntegers x
  let z : maximalIdeal v.localIntegers := ⟨x - integers h v a, (reduce_iff h v x a).mp rfl⟩
  refine ⟨(a, z), (add_sub_cancel _ _).symm, ?_⟩
  rintro ⟨b, y⟩ he
  change x = integers h v b + y.val at he
  have hy : x - integers h v b = y.val := by rw [he, add_sub_cancel_left]
  have hb : a = b := (reduce_iff h v x b).mpr (hy.symm ▸ y.property)
  exact Prod.ext hb.symm (Subtype.ext (show y.val = x - integers h v a by rw [hb, hy]))

end Liuxiv.FunctionFieldCoefficientField
