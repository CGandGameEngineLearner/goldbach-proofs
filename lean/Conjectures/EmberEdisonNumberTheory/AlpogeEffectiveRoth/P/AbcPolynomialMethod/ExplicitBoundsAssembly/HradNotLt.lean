import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ExplicitBoundsAssembly.Export
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCoordinatePolynomials.PderivEqZero

open MvPolynomial

namespace ExplicitBounds.EffectiveInequalities.RationalAbc
open Arithmetic
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

private theorem wittVectorEqAeval_2 {ι : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    (m : ℕ) (z : ι → ℤ)
    (f : MvPolynomial ι K) :
    ev K (fun _ : ι => m + 1) (wittVector_2 p K z) (grpOver p _ K f) = aeval (fun l => (z l : K) ^ p ^ m) f := by
  have h : (ev K (fun _ : ι => m + 1) (wittVector_2 p K z)).comp (grpOver p _ K) = aeval
      (fun l => (z l : K) ^ p ^ m) := by
    refine algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, grpOver, aeval_X, aeval_X, map_pow, Nat.add_sub_cancel]
    congr 1
    simp only [aevalIdentity, WittVector.coeff_mk, Nat.zero_lt_succ, ↓reduceDIte]
    exact (depEqCoeff (wittVector_2 p K z) _).trans (wittVectorIdentity_8 z l)
  exact DFunLike.congr_fun h f

private theorem logLeTrans_2 (hS : ArithmeticCondition_62) (hT : SmallRadicalEncoding) (hIooIdentity : PrimePlaceCarrierCondition_3)
    {j r m D N κ k B a b c : ℕ} (hj : 0 < j) (hr : 0 < r) (hm : 1 ≤ m) (hDN : 2 * D ≤ N)
        (hG : IsFirstStageAdmissible j r m D N)
    (hk : minSize r N κ ≤ k) (hB : 2 ≤ B) (hC : SpacePtsConditionCondition r m D N κ)
    (placeCarrier_2 : IntegerPrimeVanishingCriterion (EncodingVar r) (Fin 3) (Place r) (m + 1) 2 k B B)
    (ha : 0 < a) (hab : a ≤ b) (hcoImpl : a.Coprime b) (hc : a + b = c) (hBc : (B : ℝ) ≤ Real.log c)
    (hradImpl : Real.log (AbcStatement.naturalRadical (a * b * c)) ≤ (1 - 1 / j) * Real.log c) : False := by
  have hL : 2 ≤ Real.log c := le_trans (by exact_mod_cast hB) hBc
  have hc0 : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have hc4Impl : 4 ≤ c := by
    have h1 : Real.exp 2 ≤ c := by
      rw [← Real.exp_log hc0]
      exact Real.exp_le_exp.2 hL
    have h2 : (2 : ℝ) + 1 < Real.exp 2 := Real.add_one_lt_exp (by norm_num)
    have h3 : (3 : ℝ) < c := by linarith
    have h4 : 3 < c := by exact_mod_cast h3
    omega
  obtain ⟨z, τ, hza, hzb, hτ, hrel, hst⟩ := hT j r m D N κ k a b c hj hr hDN hG hk ha hab
      hcoImpl hc hc4Impl hradImpl
  have hk1Impl : r ^ 2 + 1 ≤ k := by
    have h1 : r ^ 2 + 1 ≤ (r + 2) ^ 3 := by nlinarith [Nat.zero_le r]
    have h2 : (r + 2) ^ 3 ≤ (r + 2) ^ 3 * (N + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos N)
    unfold minSize at hk
    linarith
  have hValueEqZero_15 : (1 : ℝ) ≤ k := by exact_mod_cast le_trans (Nat.le_add_left 1 _) hk1Impl
  have toBlocksInProof_2 := hS r k B (4 * Real.log c) hk1Impl (by linarith)
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hbc : (b : ℝ) ≤ c := by exact_mod_cast (show b ≤ c by omega)
  have hM0Impl : ((b : ℤ) * c) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (show b ≠ 0 by omega)) (by exact_mod_cast (show c ≠ 0 by omega))
  have hNormBound_4 : Arithmetic.intLogHeight ((b : ℤ) * c) ≤ k * (4 * Real.log c) := by
    have e : max 1 |(((b : ℤ) * c : ℤ) : ℝ)| = (b : ℝ) * c := by
      push_cast
      rw [abs_of_nonneg (by positivity)]
      exact max_eq_right (by nlinarith)
    have hlb : Real.log b ≤ Real.log c := Real.log_le_log (by linarith) hbc
    unfold Arithmetic.intLogHeight
    rw [e, Real.log_mul (by positivity) (by positivity)]
    nlinarith
  obtain ⟨p, hp, hPDvdM, hkp, hF⟩ := placeCarrier_2 (4 * Real.log c) z (factorizationRelation r) (stageFactor r)
      (stageMultiplicity r m D κ) τ
    (stageDegreeBound D N κ τ) ((b : ℤ) * c) (by linarith) (fun l => ⟨(hτ l).2.1, (hτ l).2.2⟩)
    (fun i => ⟨toBlocksInProof_2.1 i, hrel i⟩)
    (fun s hs => by
      obtain ⟨h1, h2, h3, h4⟩ := hst s hs
      exact ⟨fun f => ⟨toBlocksInProof_2.2 s f, (h1 f).1, (h1 f).2.1, by linarith [(h1 f).2.2]⟩, h2, h3, h4⟩)
    hM0Impl hNormBound_4
  have hK := hIooIdentity p r m D N κ k τ hC hm hDN hk hkp (fun l => ⟨(hτ l).1, (hτ l).2.2⟩)
  have h0 := hF _ hK
  rw [wittVectorEqAeval_2] at h0
  simp only [map_pow, map_mul, map_add, aeval_X, hza, hzb] at h0
  have hpb : ¬ (p : ℤ) ∣ b := fun h => hPDvdM (dvd_mul_of_dvd_left h _)
  have hpc : ¬ (p : ℤ) ∣ c := fun h => hPDvdM (dvd_mul_of_dvd_right h _)
  have hValueEqZero_18 : ((b : ℤ) : ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) ≠ 0 := mt
      (CharP.intCast_eq_zero_iff (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) p _).1 hpb
  have hcKImpl : ((a : ℤ) : ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) ^ p ^ m +
      ((b : ℤ) : ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) ^ p ^ m ≠ 0 := by
    have e : (a : ℤ) + b = c := by exact_mod_cast hc
    rw [← add_pow_char_pow, ← Int.cast_add, e]
    exact pow_ne_zero _ (mt (CharP.intCast_eq_zero_iff (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) p _).1 hpc)
  exact pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hValueEqZero_18) hcKImpl) h0

theorem logRadicalBound_of_vanishing_and_certificate : ArithmeticConditionCondition_8 := by
  intro hS hT hIooIdentity j r m D N κ k B hj hr hm hDN hG hk hB hC placeCarrier_2 a b c ha hb hcoImpl hc hBc
  by_contra hrad'
  have hradImpl := not_lt.1 hrad'
  rcases le_total a b with hab | hba
  · exact logLeTrans_2 hS hT hIooIdentity hj hr hm hDN hG hk hB hC placeCarrier_2 ha hab hcoImpl hc hBc hradImpl
  · refine logLeTrans_2 hS hT hIooIdentity hj hr hm hDN hG hk hB hC placeCarrier_2 hb hba hcoImpl.symm (by omega) hBc ?_
    rwa [mul_comm b a]

end ExplicitBounds.EffectiveInequalities.RationalAbc
