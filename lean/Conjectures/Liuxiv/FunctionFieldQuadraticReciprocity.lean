import Conjectures.Liuxiv.FunctionFieldResiduePairing
import Conjectures.Liuxiv.FunctionFieldLocalSquares

/-!
# Unramified quadratic reciprocity on a global function field

Liu, 2612.0205v1, p. 62. The residue signs of a function of even
divisor multiply to one on every conductor and hence on every
principal divisor. They define a quadratic character of the Picard
group, evaluated here on arbitrary divisors with integer coefficients.
-/

noncomputable section
namespace Liuxiv.FunctionFieldQuadraticReciprocity

open FunctionFieldResiduePairing FunctionFieldLocalSquares FunctionFieldReducedDivisor
open FunctionFieldIdeleDivisor FunctionFieldIdeleDegree FunctionFieldCharacterDivisor
open FunctionFieldPoleGrowth FunctionFieldIdeleClassLattice
open FunctionFieldAdelicRiemannRoch FunctionFieldAdeleDuality FunctionFieldPicardGroup

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]
    (h : IsGlobalFunctionField k F) (a b : Fˣ) (v : GlobalFunctionFieldPlace k F)
    (D E : GlobalFunctionFieldPlace k F →₀ ℤ)

def symbol : ℂ :=
  unitSign h (normalized h a) (normalized_zero h a) v

theorem symbol_one_iff :
    symbol h a v = 1 ↔ IsSquare (normalizedResidue h v a) :=
  sign_one_iff h _ _ _

theorem symbol_square : symbol h a v ^ 2 = 1 :=
  sign_square h _ _ _

theorem symbol_ne_zero : symbol h a v ≠ 0 := by
  intro he
  have ht := symbol_square h a v
  simp [he] at ht

theorem symbol_one : symbol h 1 v = 1 := by
  rw [symbol_one_iff,map_one]
  exact IsSquare.one

theorem symbol_mul : symbol h (a*b) v = symbol h a v * symbol h b v := by
  have hz : divisor h (normalized h a * normalized h b) = 0 := by
    rw [← map_mul,normalized_zero]
  have he := unitSign_mul h _ _ (normalized_zero h a) (normalized_zero h b) hz v
  simpa only [symbol,← map_mul] using he

theorem symbol_div : symbol h (a/b) v = symbol h a v / symbol h b v :=
  (eq_div_iff (symbol_ne_zero h b v)).mpr (by rw [← symbol_mul,div_mul_cancel])

theorem symbol_div_iff : symbol h (a/b) v = 1 ↔ symbol h a v = symbol h b v := by
  rw [symbol_div,div_eq_one_iff_eq (symbol_ne_zero h b v)]

def value (h : IsGlobalFunctionField k F) (a : Fˣ) : AddChar (GlobalFunctionFieldPlace k F →₀ ℤ) ℂ where
  toFun B := B.prod (fun w n => symbol h a w ^ n)
  map_zero_eq_one' := by simp
  map_add_eq_mul' _ _ := Finsupp.prod_add_index' (fun _ => zpow_zero _)
    (fun w i j => zpow_add₀ (symbol_ne_zero h a w) i j)

theorem value_apply : value h a D = ∏ w ∈ D.support, symbol h a w ^ D w := rfl

theorem value_single (n : ℤ) :
    value h a (Finsupp.single v n) = symbol h a v ^ n :=
  Finsupp.prod_single_index (h := fun w (i : ℤ) => symbol h a w ^ i) (zpow_zero _)

theorem value_place : value h a (Finsupp.single v 1) = symbol h a v := by
  rw [value_single,zpow_one]

theorem value_square : value h a D ^ 2 = 1 := by
  rw [value_apply,← Finset.prod_pow]
  refine Finset.prod_eq_one (fun w _ => ?_)
  rw [← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast,symbol_square,one_zpow]

theorem value_double : value h a (D+D) = 1 := by
  rw [AddChar.map_add_eq_mul,← pow_two,value_square]

theorem value_parity : value h a (parity D) = value h a D := by
  have he := value_double h a (half D)
  rw [half_parity,AddChar.map_add_eq_mul] at he
  have hs := value_square h a D
  rw [pow_two] at hs
  exact mul_left_cancel₀ (left_ne_zero_of_mul (he.trans_ne one_ne_zero)) (he.trans hs.symm)

theorem value_reduced (hd : reduced D) :
    value h a D = ∏ i : D.support, symbol h a i.val := by
  rw [value_apply,← Finset.prod_attach]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [at_support D hd i,zpow_one]

theorem value_conductor (χ : AddChar (FunctionFieldAdeleRing k F) ℂ)
    (hn : χ ≠ 0) (hp : principalTrivial h χ) (hl : IsLocallyConstant χ)
    (ho : ringChar F ≠ 2) (hd : conductor h χ D)
    (he : principalDivisor h a = E+E) : value h a D = 1 := by
  rw [← value_parity,value_reduced _ _ _ (parity_reduced _)]
  exact conductor_signs h χ D (lift h E) (normalized h a) a hn hp hl ho hd
    (normalized_zero h a) (normalized_factor h a E he)

theorem orbit_ne (χ : AddChar (FunctionFieldAdeleRing k F) ℂ) (hn : χ ≠ 0) :
    orbit h χ b.val ≠ 0 :=
  fun he => b.ne_zero (orbit_injective h χ hn (he.trans (map_zero _).symm))

theorem orbit_locally_constant (χ : AddChar (FunctionFieldAdeleRing k F) ℂ)
    (hl : IsLocallyConstant χ) : IsLocallyConstant (orbit h χ b.val) :=
  hl.comp_continuous (continuous_const.mul continuous_id)

theorem reciprocity (ho : ringChar F ≠ 2) (he : principalDivisor h a = E+E) :
    value h a (principalDivisor h b) = 1 := by
  obtain ⟨χ,K,hn,hp,hl,hd⟩ := exists_pair h
  have hf := value_conductor h a _ E _ (orbit_ne h b χ hn)
    (orbit_principal h χ hp b.val) (orbit_locally_constant h b χ hl) ho
    (conductor_orbit h χ K hd b) he
  rwa [AddChar.map_add_eq_mul,value_conductor h a K E χ hn hp hl ho hd he,one_mul] at hf

theorem reciprocity_product (ho : ringChar F ≠ 2) (he : principalDivisor h a = E+E) :
    ∏ w ∈ (principalDivisor h b).support, symbol h a w ^ principalDivisor h b w = 1 :=
  reciprocity h a b E ho he

theorem value_eq_of_class (B : GlobalFunctionFieldPlace k F →₀ ℤ)
    (ho : ringChar F ≠ 2) (he : principalDivisor h a = E+E)
    (hd : mk h D = mk h B) : value h a D = value h a B := by
  obtain ⟨x,hx⟩ := (mk_eq_iff h _ _).mp hd
  rw [hx,AddChar.map_add_eq_mul,reciprocity h a x E ho he,mul_one]

def classChar (ho : ringChar F ≠ 2) (he : principalDivisor h a = E+E) :
    AddChar (DivisorClass h) ℂ :=
  AddChar.toAddMonoidHomEquiv.symm (QuotientAddGroup.lift (principalDivisors h)
    (value h a).toAddMonoidHom (by
      rintro _ ⟨x,rfl⟩
      exact reciprocity h a x E ho he))

theorem classChar_mk (ho : ringChar F ≠ 2) (he : principalDivisor h a = E+E) :
    classChar h a E ho he (mk h D) = value h a D := rfl

theorem classChar_place (ho : ringChar F ≠ 2) (he : principalDivisor h a = E+E) :
    classChar h a E ho he (mk h (Finsupp.single v 1)) = symbol h a v :=
  value_place h a v

theorem classChar_square (ho : ringChar F ≠ 2) (he : principalDivisor h a = E+E)
    (P : DivisorClass h) : classChar h a E ho he P ^ 2 = 1 := by
  obtain ⟨B,rfl⟩ := mk_surjective h P
  exact value_square h a B

theorem classChar_conductor (χ : AddChar (FunctionFieldAdeleRing k F) ℂ)
    (hn : χ ≠ 0) (hp : principalTrivial h χ) (hl : IsLocallyConstant χ)
    (ho : ringChar F ≠ 2) (hd : conductor h χ D)
    (he : principalDivisor h a = E+E) : classChar h a E ho he (mk h D) = 1 :=
  value_conductor h a D E χ hn hp hl ho hd he

theorem symbol_criterion (ho : ringChar F ≠ 2)
    (ha : principalDivisor h a = D+D) (hb : principalDivisor h b = E+E) :
    IsSquare (a/b) ↔ ∀ w, symbol h a w = symbol h b w := by
  have he : parity (principalDivisor h a) = parity (principalDivisor h b) :=
    ((parity_zero_iff _).mpr ⟨D,ha⟩).trans ((parity_zero_iff _).mpr ⟨E,hb⟩).symm
  rw [ratio_test h a b ho,and_iff_right he]
  exact forall_congr' (fun w => by
    rw [← symbol_div_iff,symbol_one_iff,normalizedResidue_div])

theorem value_equal_iff :
    value h a = value h b ↔ ∀ w, symbol h a w = symbol h b w := by
  refine ⟨fun he w => ?_,fun he => ?_⟩
  · rw [← value_place,← value_place,he]
  apply AddChar.ext
  intro B
  simp only [value_apply,he]

theorem classChar_equal_iff (ho : ringChar F ≠ 2)
    (ha : principalDivisor h a = D+D) (hb : principalDivisor h b = E+E) :
    classChar h a D ho ha = classChar h b E ho hb ↔ IsSquare (a/b) := by
  rw [symbol_criterion h a b D E ho ha hb,← value_equal_iff]
  constructor
  · intro he
    apply AddChar.ext
    intro B
    exact DFunLike.congr_fun he (mk h B)
  intro he
  apply AddChar.ext
  intro P
  obtain ⟨B,rfl⟩ := mk_surjective h P
  exact DFunLike.congr_fun he B

theorem classChar_zero_iff (ho : ringChar F ≠ 2) (ha : principalDivisor h a = D+D) :
    classChar h a D ho ha = 0 ↔ IsSquare a := by
  have h1 : principalDivisor h 1 = 0+0 := by rw [principal_one,zero_add]
  have he : classChar h 1 0 ho h1 = 0 := by
    apply AddChar.ext
    intro P
    obtain ⟨B,rfl⟩ := mk_surjective h P
    rw [classChar_mk,value_apply]
    change _ = (1 : ℂ)
    simp only [symbol_one,one_zpow,Finset.prod_const_one]
  rw [← he,classChar_equal_iff,div_one]

end Liuxiv.FunctionFieldQuadraticReciprocity
