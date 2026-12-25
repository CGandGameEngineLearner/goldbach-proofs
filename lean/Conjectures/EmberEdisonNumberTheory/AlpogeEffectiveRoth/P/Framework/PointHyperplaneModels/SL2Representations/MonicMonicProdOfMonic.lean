module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.Isomorphic

@[expose] public section

open Polynomial
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.RatFuncOnePointTheory
variable {K : Type} [Field K]

abbrev mNePolynomial : K[X] →+* RatFunc K := algebraMap K[X] (RatFunc K)
abbrev aevalIdentity (c : K) : RatFunc K := RatFunc.X - RatFunc.C c

theorem subEqAevalIdentity (c : K) : mNePolynomial (X - C c) = aevalIdentity c := by simp
theorem iffNotIffNotNotNot {p : K[X]} (h : p ≠ 0) : mNePolynomial p ≠ 0 := RatFunc.algebraMap_ne_zero h
theorem aevalIdentityNeZero (c : K) : aevalIdentity c ≠ 0 := subEqAevalIdentity c ▸ iffNotIffNotNotNot (X_sub_C_ne_zero c)
theorem denomEqNum (r : RatFunc K) : mNePolynomial r.denom * r = mNePolynomial r.num := by
  have h := iffNotIffNotNotNot r.denom_ne_zero
  rw [mul_comm, ← eq_div_iff h, r.num_div_denom]

theorem onePoint_27 {c : K} (p : K[X]) {q : K[X]} (hq : q.eval c ≠ 0) : ElimIntDegreeCondition (c : OnePoint K) (mNePolynomial p / mNePolynomial q) :=
  fun h => hq (eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_div_dvd p q) h)

theorem onePointIffIntDegree {r : RatFunc K} : ElimIntDegreeCondition OnePoint.infty r ↔ r.intDegree ≤ 0 := Iff.rfl

theorem onePointRec {s : OnePoint K} {r r' : RatFunc K} (h : ElimIntDegreeCondition s r) (h' : ElimIntDegreeCondition s r') : ElimIntDegreeCondition s (r * r') := by
  induction s using OnePoint.rec with
  | infty =>
    rw [onePointIffIntDegree] at *
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    rcases eq_or_ne r' 0 with rfl | hr'
    · simp
    rw [RatFunc.intDegree_mul hr hr']; omega
  | coe c =>
    intro h₀
    have := eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_mul_dvd r r') h₀
    rw [eval_mul] at this
    exact mul_ne_zero h h' this

theorem onePointRec_2 {s : OnePoint K} {r r' : RatFunc K} (h : ElimIntDegreeCondition s r) (h' : ElimIntDegreeCondition s r') : ElimIntDegreeCondition s (r + r') := by
  induction s using OnePoint.rec with
  | infty =>
    rw [onePointIffIntDegree] at *
    rcases eq_or_ne (r + r') 0 with h₀ | h₀
    · simp [h₀]
    exact (RatFunc.intDegree_add_le h₀).trans (max_le h h')
  | coe c =>
    intro h₀
    have := eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_add_dvd r r') h₀
    rw [eval_mul] at this
    exact mul_ne_zero h h' this

theorem ratFunc_65 (s : OnePoint K) (a : K) : ElimIntDegreeCondition s (RatFunc.C a) := by
  induction s using OnePoint.rec with
  | infty => simp [onePointIffIntDegree]
  | coe c => simp [ElimIntDegreeCondition]

def idealMvPowerSeries (s : OnePoint K) : Subalgebra K (RatFunc K) where
  carrier := {r | ElimIntDegreeCondition s r}
  mul_mem' := onePointRec
  add_mem' := onePointRec_2
  algebraMap_mem' := ratFunc_65 s

theorem genMembership_2 {s : OnePoint K} {r : RatFunc K} : r ∈ idealMvPowerSeries s ↔ ElimIntDegreeCondition s r := Iff.rfl
theorem onePointMembership (c : K) (p : K[X]) : mNePolynomial p ∈ idealMvPowerSeries (c : OnePoint K) := by simp [genMembership_2, ElimIntDegreeCondition]
theorem aevalIdentityMemOnePoint_3 (c c' : K) : aevalIdentity c' ∈ idealMvPowerSeries (c : OnePoint K) := subEqAevalIdentity c' ▸ onePointMembership c _
theorem presheafMemLocalRing {c : K} (p : K[X]) {q : K[X]} (hq : q.eval c ≠ 0) : mNePolynomial p / mNePolynomial q ∈ idealMvPowerSeries (c : OnePoint K) :=
  onePoint_27 p hq
theorem detDistinct {c : K} {q : K[X]} (hq : q.eval c ≠ 0) : (mNePolynomial q)⁻¹ ∈ idealMvPowerSeries (c : OnePoint K) := by
  simpa using presheafMemLocalRing 1 hq
theorem aevalIdentityMemOnePoint (c : K) {a : ℤ} (ha : 0 ≤ a) : aevalIdentity c ^ a ∈ idealMvPowerSeries (c : OnePoint K) := by
  lift a to ℕ using ha
  rw [zpow_natCast]
  exact pow_mem (aevalIdentityMemOnePoint_3 c c) a

theorem ratFuncEqA (a : ℤ) : (RatFunc.X ^ a : RatFunc K).intDegree = a := by
  have h (n : ℕ) : (RatFunc.X ^ n : RatFunc K).intDegree = n := by
    rw [← RatFunc.algebraMap_X, ← map_pow, RatFunc.intDegree_polynomial, natDegree_X_pow]
  rcases a with n | n
  · simpa using h n
  · rw [zpow_negSucc, RatFunc.intDegree_inv, h]; rfl

theorem ratFuncIffNatDegree (a : ℤ) {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    RatFunc.X ^ a * (mNePolynomial p / mNePolynomial q) ∈ idealMvPowerSeries (OnePoint.infty : OnePoint K) ↔ a + p.natDegree ≤ q.natDegree := by
  rw [genMembership_2, onePointIffIntDegree, RatFunc.intDegree_mul (zpow_ne_zero _ RatFunc.X_ne_zero)
    (div_ne_zero (iffNotIffNotNotNot hp) (iffNotIffNotNotNot hq)), RatFunc.intDegree_div (iffNotIffNotNotNot hp) (iffNotIffNotNotNot hq),
    ratFuncEqA, RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
  omega
theorem ratFuncMemOnePoint (a : ℤ) {p q : K[X]} (hq : q ≠ 0) (h : a + p.natDegree ≤ q.natDegree) :
    RatFunc.X ^ a * (mNePolynomial p / mNePolynomial q) ∈ idealMvPowerSeries (OnePoint.infty : OnePoint K) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · exact (ratFuncIffNatDegree a hp hq).2 h
theorem ratFuncMemOnePoint_2 {a : ℤ} (ha : a ≤ 0) : RatFunc.X ^ a ∈ idealMvPowerSeries (OnePoint.infty : OnePoint K) := by
  rwa [genMembership_2, onePointIffIntDegree, ratFuncEqA]

theorem powDvdP_2 {c : K} {p : K[X]} {j : ℕ} {r : RatFunc K} (hr : r ∈ idealMvPowerSeries (c : OnePoint K))
    (h : mNePolynomial p = aevalIdentity c ^ j * r) : (X - C c) ^ j ∣ p := by
  have hc : IsCoprime ((X - C c) ^ j) r.denom :=
    ((irreducible_X_sub_C c).coprime_iff_not_dvd.2 fun hd => hr (dvd_iff_isRoot.1 hd)).pow_left
  refine hc.dvd_of_dvd_mul_left ⟨r.num, RatFunc.algebraMap_injective K ?_⟩
  rw [map_mul, map_mul, map_pow, subEqAevalIdentity, h, ← denomEqNum r]
  ring

theorem valueEqZero_274 {c : K} {e : ℕ} (a : Fin e → K) (j : Fin e)
    (h : (X - C c) ^ ((j : ℕ) + 1) ∣ ∑ i : Fin e, a i • (X - C c) ^ (i : ℕ)) : a j = 0 := by
  have h' := _root_.map_dvd (taylorAlgHom c) h
  simp only [map_pow, map_sum, map_smul, map_sub, taylorAlgHom_apply, taylor_X, taylor_C, add_sub_cancel_right] at h'
  have := X_pow_dvd_iff.1 h' j (Nat.lt_succ_self _)
  simpa [finsetSum_coeff, coeff_X_pow, Fin.val_inj] using this

section CoprimeCardCondition
variable {k : ℕ} (b : Fin k → K) (n : Fin k → ℕ)
def monicMonicProdOfMonic : K[X] := ∏ v, (X - C (b v)) ^ n v
theorem monicInProof_19 : (monicMonicProdOfMonic b n).Monic := monic_prod_of_monic _ _ fun _ _ => (monic_X_sub_C _).pow _
theorem valueNeZero_62 : monicMonicProdOfMonic b n ≠ 0 := (monicInProof_19 b n).ne_zero
theorem natDegreeEqSum : (monicMonicProdOfMonic b n).natDegree = ∑ v, n v := by
  rw [monicMonicProdOfMonic, natDegree_prod_of_monic _ _ fun _ _ => (monic_X_sub_C _).pow _]
  simp [natDegree_pow]
variable {b}
theorem evalNeZero_13 {s : K} (hs : ∀ v, s ≠ b v) : (monicMonicProdOfMonic b n).eval s ≠ 0 := by
  rw [monicMonicProdOfMonic, eval_prod]
  exact Finset.prod_ne_zero_iff.2 fun v _ => by simp [sub_eq_zero, hs v]
theorem evalNePow (hb : Function.Injective b) (v : Fin k) :
    ∃ q : K[X], q.eval (b v) ≠ 0 ∧ monicMonicProdOfMonic b n = (X - C (b v)) ^ n v * q := by
  refine ⟨∏ w ∈ Finset.univ.erase v, (X - C (b w)) ^ n w, ?_, (Finset.mul_prod_erase _ _ (Finset.mem_univ v)).symm⟩
  rw [eval_prod]
  refine Finset.prod_ne_zero_iff.2 fun w hw => ?_
  simp [sub_eq_zero, hb.eq_iff, (Finset.ne_of_mem_erase hw).symm]
end CoprimeCardCondition

end ArithmeticProofFramework.ResidueGeometry.RatFuncOnePointTheory
