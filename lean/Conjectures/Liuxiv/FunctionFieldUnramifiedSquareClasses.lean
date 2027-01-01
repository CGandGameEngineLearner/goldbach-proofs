import Conjectures.Liuxiv.FunctionFieldPicardGroup
import Conjectures.Liuxiv.DegreeQuadraticCharacters

/-!
# Functions of even order modulo squares

Liu, 2612.0205v1, p. 62. Over the full finite field of constants of odd
characteristic, two copies of the two-torsion of the Picard group index
the square classes of functions with even divisor. This provides actual
rational representatives without adjoining a square root.
-/

noncomputable section
namespace Liuxiv.FunctionFieldUnramifiedSquareClasses

open FunctionFieldPicardGroup FunctionFieldIdeleClassDegree FunctionFieldPoleGrowth
open PrincipalAdeleDiscreteness DegreeQuadraticCharacters FunctionFieldIdeleDegree

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]
    (h : IsGlobalFunctionField k F) (c : kˣ) (a : Fˣ)

omit [Algebra (RatFunc k) F] in
theorem constant_char : ringChar k = ringChar F :=
  CharP.eq k (ringChar.charP _) (RingHom.charP (algebraMap k F) (algebraMap k F).injective _)

include h in
theorem nonsquare_constant (ho : ringChar F ≠ 2) : ∃ c : kˣ, ¬IsSquare c := by
  classical
  have : Finite k := h.1
  let := Fintype.ofFinite k
  obtain ⟨d,hd⟩ := quadraticChar_exists_neg_one' (show ringChar k ≠ 2 by
    rwa [constant_char (F := F)])
  exact ⟨d,fun hs => quadraticChar_neg_one_iff_not_isSquare.mp hd
    (Units.isSquare_coe_iff.mpr hs)⟩

theorem principal_div (a b : Fˣ) :
    principalDivisor h (a/b) = principalDivisor h a - principalDivisor h b := by
  rw [div_eq_mul_inv,principal_mul,principal_inv,sub_eq_add_neg]

theorem principal_constant : principalDivisor h (constantUnits k F c) = 0 :=
  (principal_eq_zero_iff h _).mpr ⟨c,rfl⟩

omit [Algebra (RatFunc k) F] in
theorem constant_injective : Function.Injective (constantUnits k F) :=
  fun _ _ he => Units.ext ((algebraMap k F).injective (congrArg Units.val he))

omit [Algebra (RatFunc k) F] in
theorem double_injective (D E : GlobalFunctionFieldPlace k F →₀ ℤ)
    (he : D+D = E+E) : D = E := by
  ext w
  have he' := DFunLike.congr_fun he w
  rw [Finsupp.add_apply,Finsupp.add_apply] at he'
  omega

include h in
theorem constant_square :
    IsSquare (constantUnits k F c) ↔ IsSquare c := by
  refine ⟨?_,IsSquare.map _⟩
  rintro ⟨d,hd⟩
  have hz := principal_constant h c
  rw [hd,principal_mul] at hz
  have he := double_injective _ 0 (hz.trans (zero_add _).symm)
  obtain ⟨z,rfl⟩ := (principal_eq_zero_iff h d).mp he
  exact ⟨z,constant_injective (F := F) (hd.trans (map_mul _ _ _).symm)⟩

def factor (c : kˣ) (i : Bool) : kˣ := if i then c else 1

omit [Algebra (RatFunc k) F] [Algebra k F] in
theorem factor_ratio (hc : ¬IsSquare c) (i j : Bool) :
    IsSquare (factor c i / factor c j) ↔ i = j := by
  cases i <;> cases j <;> simp [factor,hc,isSquare_inv,IsSquare.one]

omit [Algebra (RatFunc k) F] [Algebra k F] in
theorem constant_cover [Finite k] (hc : ¬IsSquare c) (d : kˣ) :
    ∃ i, IsSquare (d / factor c i) := by
  classical
  let := Fintype.ofFinite k
  by_cases hd : IsSquare d
  · exact ⟨false,by simpa [factor] using hd⟩
  refine ⟨true,?_⟩
  have hd' : quadraticChar k d.val = -1 :=
    quadraticChar_neg_one_iff_not_isSquare.mpr (mt Units.isSquare_coe_iff.mp hd)
  have hc' : quadraticChar k (c⁻¹).val = -1 :=
    quadraticChar_neg_one_iff_not_isSquare.mpr (mt Units.isSquare_coe_iff.mp
      (mt isSquare_inv.mp hc))
  rw [← Units.isSquare_coe_iff,← quadraticChar_one_iff_isSquare (Units.ne_zero _)]
  change quadraticChar k (d.val * (c⁻¹).val) = 1
  rw [map_mul,hd',hc',neg_mul_neg,one_mul]

abbrev Labels := Index (DivisorClass h)

variable (P : Torsion (DivisorClass h))

def representative : GlobalFunctionFieldPlace k F →₀ ℤ :=
  (mk_surjective h P.val).choose

theorem representative_class : mk h (representative h P) = P.val :=
  (mk_surjective h P.val).choose_spec

theorem has_function :
    ∃ x : Fˣ, principalDivisor h x = representative h P + representative h P := by
  rw [← mk_zero_iff,map_add,representative_class]
  exact P.property

def radicand : Fˣ := (has_function h P).choose

theorem radicand_divisor :
    principalDivisor h (radicand h P) = representative h P + representative h P :=
  (has_function h P).choose_spec

variable (p q : Labels h)

def sample : Fˣ :=
  constantUnits k F (factor c p.1) * radicand h p.2

theorem sample_divisor :
    principalDivisor h (sample h c p) = representative h p.2 + representative h p.2 := by
  rw [sample,principal_mul,principal_constant,zero_add,radicand_divisor]

theorem recover_class (hs : IsSquare (sample h c p / sample h c q)) : p.2 = q.2 := by
  obtain ⟨t,ht⟩ := hs
  have he := congrArg (principalDivisor h) ht
  rw [principal_div,sample_divisor,sample_divisor,principal_mul] at he
  have hx : representative h p.2 - representative h q.2 = principalDivisor h t :=
    double_injective _ _ (by rw [← he]; abel)
  apply Subtype.ext
  rw [← representative_class h p.2,← representative_class h q.2,← sub_eq_zero,← map_sub,hx,mk_principal]

theorem sample_iff (hc : ¬IsSquare c) :
    IsSquare (sample h c p / sample h c q) ↔ p = q := by
  refine ⟨fun hs => ?_,?_⟩
  · have he := recover_class h c p q hs
    refine Prod.ext ?_ he
    rw [sample,sample,he,mul_div_mul_right_eq_div,← map_div,constant_square h,factor_ratio c hc] at hs
    exact hs
  rintro rfl
  rw [div_self']
  exact IsSquare.one

theorem class_of_even (D : GlobalFunctionFieldPlace k F →₀ ℤ)
    (he : principalDivisor h a = D+D) : mk h D ∈ Torsion (DivisorClass h) := by
  rw [torsion_iff,← map_add,← he,mk_principal]

theorem ratio_constant (D : GlobalFunctionFieldPlace k F →₀ ℤ)
    (he : principalDivisor h a = D+D) (hP : P.val = mk h D) :
    ∃ d : kˣ, ∃ z : Fˣ, a = constantUnits k F d * (radicand h P * z^2) := by
  have hm := (representative_class h P).trans hP
  obtain ⟨z,hz⟩ := (mk_eq_iff h D _).mp hm.symm
  have h0 : principalDivisor h (a / (radicand h P * z^2)) = 0 := by
    rw [principal_div,principal_mul,pow_two,principal_mul,radicand_divisor,he,hz]
    abel
  obtain ⟨d,hd⟩ := (principal_eq_zero_iff h _).mp h0
  exact ⟨d,z,(div_eq_iff_eq_mul.mp hd.symm)⟩

theorem sample_exists (hc : ¬IsSquare c) (D : GlobalFunctionFieldPlace k F →₀ ℤ)
    (he : principalDivisor h a = D+D) :
    ∃ p : Labels h, IsSquare (a / sample h c p) := by
  have : Finite k := h.1
  let P : Torsion (DivisorClass h) := ⟨mk h D,class_of_even h a D he⟩
  obtain ⟨d,z,hd⟩ := ratio_constant h a P D he rfl
  obtain ⟨i,hi⟩ := constant_cover c hc d
  refine ⟨(i,P),?_⟩
  have hs := (hi.map (constantUnits k F)).mul (IsSquare.sq z)
  rw [map_div] at hs
  rw [hd,sample]
  change IsSquare (constantUnits k F d * (radicand h P * z ^ 2) /
    (constantUnits k F (factor c i) * radicand h P))
  rw [mul_comm (radicand h P),← mul_assoc,mul_div_mul_right_eq_div,← div_mul_eq_mul_div]
  exact hs

theorem classification (hc : ¬IsSquare c) :
    (∃ D, principalDivisor h a = D+D) ↔ ∃! p : Labels h, IsSquare (a / sample h c p) := by
  constructor
  · rintro ⟨D,hD⟩
    obtain ⟨p,hp⟩ := sample_exists h c a hc D hD
    refine ⟨p,hp,fun q hq => (sample_iff h c q p hc).mp ?_⟩
    simpa using hp.div hq
  rintro ⟨p,⟨z,hz⟩,_⟩
  rw [div_eq_iff_eq_mul] at hz
  refine ⟨principalDivisor h z + representative h p.2,?_⟩
  rw [hz,principal_mul,principal_mul,sample_divisor]
  abel

theorem nonzero_degree : ∃ P, picardDegree h P ≠ 0 := by
  obtain ⟨v⟩ := nonempty_place h
  refine ⟨mk h (Finsupp.single v 1),?_⟩
  rw [picardDegree_mk,weighted_single,mul_one]
  exact_mod_cast (degree_pos v h).ne'

theorem labels_finite : Finite (Labels h) := by
  have := finite_torsion (picardDegree h) (finite_degree_zero h)
  unfold Labels Index
  infer_instance

theorem labels_card : Nat.card (Labels h) = 2 * Nat.card (Torsion (DivisorClass h)) := by
  rw [Labels,Index,Nat.card_prod,show Nat.card Bool = 2 by simp]

theorem dual_cardinality :
    Nat.card (AddChar (ModTwo (DivisorClass h)) ℂ) = Nat.card (Labels h) := by
  have := finite_quotient (picardDegree h) (finite_degree_zero h)
  rw [dual_card,exact_card (picardDegree h) (finite_degree_zero h) (nonzero_degree h),labels_card]

end Liuxiv.FunctionFieldUnramifiedSquareClasses
