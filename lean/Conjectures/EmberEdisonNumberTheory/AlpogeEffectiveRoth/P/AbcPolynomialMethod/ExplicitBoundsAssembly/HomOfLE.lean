import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ExplicitBoundsAssembly.Export
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCoordinatePolynomials.PderivEqZero
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCoordinatePolynomials.Submodule
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.EffectiveSubspaceTheorem.ElimInrDep

noncomputable section
namespace ExplicitBounds.EffectiveInequalities.RationalAbc
open Arithmetic
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

namespace SubsetReflCoeffMonomialMulTheory_2

variable {K : Type} [Field K] {m : ℕ}

def elimInr_7 {m : ℕ} (v : Fin 3) (w : elimInr (depInProof 2 (m + 1))) : elimInr fun _ : Fin 3 => m + 1 :=
  ⟨(v, w.1.2), w.2⟩

def homOfLEImpl (m : ℕ) (j : Fin 2) (v : Fin 3) : idealMvPowerSeries K (depInProof 2 (m + 1)) →ₐ[K] idealMvPowerSeries K fun _ :
    Fin 3 => m + 1 :=
  aeval fun w => if w.1.1 = j then X (elimInr_7 v w) else 0

theorem singleEqCoord {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] [Algebra K S] (j : Fin 2)
    (v : Fin 3) (y : Pt p (Fin 3) S)
    (Q : idealMvPowerSeries K (depInProof 2 (m + 1))) :
    ev K (depInProof 2 (m + 1)) (Pi.single j (y v) : Pt p (Fin 2) S) Q =
      ev K (fun _ : Fin 3 => m + 1) y (homOfLEImpl m j v Q) := by
  have h : (ev K (depInProof 2 (m + 1)) (Pi.single j (y v) : Pt p (Fin 2) S)) =
      (ev K (fun _ : Fin 3 => m + 1) y).comp (homOfLEImpl m j v) := by
    refine algHom_ext fun w => ?_
    rw [AlgHom.comp_apply, depEqCoeff, homOfLEImpl, aeval_X, Pi.single_apply]
    by_cases hw : w.1.1 = j
    · simp only [hw, ↓reduceIte, depEqCoeff]
      rfl
    · simp only [hw, ↓reduceIte, map_zero, WittVector.zero_coeff]
  exact DFunLike.congr_fun h Q

theorem homOfLEInProof (p : ℕ) [Fact p.Prime] (j : Fin 2) (v : Fin 3)
    (I : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) :
    homOfLEImpl (K := K) m j v (monomial I 1) ∈ submoduleDep_2 p (fun _ : Fin 3 => m + 1) K 1 (asIdealEqP p 1 I) := by
  classical
  induction I using Finsupp.induction with
  | zero =>
    rw [monomial_zero', C_1, map_one, show asIdealEqP p 1 (0 : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) = 0 from map_zero _]
    simpa using powMemDep_2 (p := p) (ω := (1 : Fin 3 → ℝ)) (γ := 0)
        (Q := (0 : idealMvPowerSeries K fun _ : Fin 3 => m + 1))
      (zero_mem _) 0
  | single_add w n I _ hn ih =>
    rw [monomial_single_add, map_mul, map_pow, mLeAdd, SigDepTheory.finsuppEqMul]
    refine mulMemDep_3 ?_ ih
    rw [homOfLEImpl, aeval_X]
    split_ifs with hw
    · have h := SigDepTheory.depMemSubmoduleDep_2 (p := p) (K := K) (ω := (1 : Fin 3 → ℝ))
        (elimInr_7 v w) n
      have hRangeNotMem : natDegreeBound p (elimInr_7 v w) = natDegreeBound p w := rfl
      simpa [hRangeNotMem] using h
    · rw [zero_pow hn]
      exact zero_mem _

end SubsetReflCoeffMonomialMulTheory_2
open SubsetReflCoeffMonomialMulTheory_2

theorem outPrime_10 : ArithmeticConditionCondition_16 := by
  classical
  intro hparImpl hdegImpl p _ K _ r m N G k v e g P hk hP hvImpl hg
  obtain ⟨ψ, hMvPolynomialIdentity_11, hNatDegreeIdentity_9, hMvPolynomial_5⟩ := hparImpl p K r m v e
  obtain ⟨hMinpolyIdentity_2, hNatDegreeEqComputeDegree⟩ := hdegImpl p K r m
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have he : ((((e : ℕ) + 1 : ℕ) : ℝ) + 1) ≤ r + 1 := by
    have := e.isLt
    exact_mod_cast (by omega : (e : ℕ) + 1 + 1 ≤ r + 1)
  have hValueEqZero_15 : ((r : ℝ) + 2) ^ 3 * (N + 1) ≤ k := by exact_mod_cast hk
  have integerInProof_15 : (N : ℝ) ≤ k := by
    have h : N ≤ k := le_trans (le_trans (Nat.le_succ N)
        (Nat.le_mul_of_pos_left _ (by positivity))) hk
    exact_mod_cast h
  have hbound : ((r : ℝ) ^ 2 + 1) * (((((e : ℕ) + 1 : ℕ) : ℝ) + 1) * N) +
      ((r : ℝ) ^ 2 + 1) * 1 ≤ k := by
    have h1 : ((r : ℝ) ^ 2 + 1) * (((((e : ℕ) + 1 : ℕ) : ℝ) + 1) * N) ≤ ((r : ℝ) ^ 2 + 1) *
        ((r + 1) * N) := by
      gcongr
    nlinarith [mul_nonneg hr hN, mul_nonneg (mul_nonneg hr hr) hN, mul_nonneg (mul_nonneg hr hr) hr]
  have mono : ∀ {Q : idealMvPowerSeries K fun _ : EncodingVar r => m + 1} {γ γ' : ℝ}, Q ∈ submoduleDep p _ K 1 γ → γ ≤ γ' →
      Q ∈ submoduleDep p _ K 1 γ' := fun h hγ => depIffSupport.2 fun a ha => (depIffSupport.1 h a ha).trans hγ
  have hI0 : ∀ I : ProjectiveVarietiesCondition (depInProof 2 (m + 1)), 0 ≤ asIdealEqP p 1 I := fun I => degreeNonneg
      (fun _ => zero_le_one) I
  rw [hMvPolynomial_5 P, aevalIdentity_10 _ _ P (subset_refl _)]
  refine Submodule.sum_mem _ fun I _ => ?_
  rw [← subfieldIdentity ψ, singleEqCoord (![0, 1, 0] v) v (placeCarrier p K r m)]
  have polynomialInProof_117 : D p K I P ∈ submoduleDep p _ K 1 N :=
    depIffSupport.2 fun a ha => (depIffSupport.1 (depMembership I hP) a ha).trans (by linarith [hI0 I])
  have hAevalEqMulLeMulRight := hMinpolyIdentity_2 v ((e : ℕ) + 1) N (D p K I P) hN polynomialInProof_117
  have hBeq := homOfLEInProof (K := K) p (![0, 1, 0] v) v I
  by_cases h1 : 1 ≤ asIdealEqP p 1 I
  · by_cases hIN : asIdealEqP p 1 I ≤ N
    · have mvPolynomialInProof_1019 : ev K _ (placeCarrier p K r m) (homOfLEImpl m (![0, 1, 0] v) v (monomial I 1)) ∈
          submoduleInProof_15 p K (m + 1) k (placeCarrier p K r m) := by
        refine Submodule.mem_map_of_mem (f := (ev K _ (placeCarrier p K r m)).toLinearMap) ⟨?_, ?_⟩
        · exact depIffSupport_3.2 fun a ha => (depIffSupport_2.1 hBeq a ha).symm ▸ h1
        · refine depIffSupport.2 fun a ha => ?_
          rw [depIffSupport_2.1 hBeq a ha]
          linarith
      rw [mul_comm (ψ _) _]
      exact Submodule.mul_mem_mul (Submodule.mem_sup_right mvPolynomialInProof_1019)
        (mono (hNatDegreeIdentity_9 _ _ (by positivity) hAevalEqMulLeMulRight) (by nlinarith))
    · have hz : D p K I P = 0 := by
        by_contra hNeInProof
        obtain ⟨a, ha⟩ := support_nonempty.2 hNeInProof
        have h2 := depIffSupport.1 (depMembership I hP) a ha
        linarith [hI0 a]
      rw [hz, map_zero, map_zero, zero_mul]
      exact zero_mem _
  · replace h1 := not_le.1 h1
    have hM : ∀ a ∈ (ev K _ (sigInProof p K m v ((e : ℕ) + 1)) (D p K I P)).support,
        p ^ m * G ≤ a (succPos m) := by
      intro a ha
      have h2 : g - ((((e : ℕ) + 1 : ℕ) : ℝ) + m + 1) * asIdealEqP p 1 I ≤ (a (succPos m) : ℝ) / (p : ℝ) ^ m :=
        submoduleIffSig.1 hvImpl I ha
      rw [le_div_iff₀ (by positivity)] at h2
      have h3 : (G : ℝ) ≤ g - ((((e : ℕ) + 1 : ℕ) : ℝ) + m + 1) * asIdealEqP p 1 I := by
        push_cast at hg ⊢
        nlinarith [hI0 I]
      have h4 : ((p ^ m * G : ℕ) : ℝ) ≤ a (succPos m) := by
        push_cast
        nlinarith [pow_pos hp m]
      exact_mod_cast h4
    obtain ⟨R, hR⟩ := SigDepTheory.powDvdA_2 hM
    have hDegreeLeMul : R ∈ submoduleDep p _ K 1 (((((e : ℕ) + 1 : ℕ) : ℝ) + 1) * N) := by
      refine depIffSupport.2 fun b hb => ?_
      have hs : Finsupp.single (succPos m) (p ^ m * G) + b ∈
          (ev K _ (sigInProof p K m v ((e : ℕ) + 1)) (D p K I P)).support := by
        rw [hR, mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul, one_mul]
        exact mem_support_iff.1 hb
      have h5 := depIffSupport.1 hAevalEqMulLeMulRight _ hs
      rw [mLeAdd] at h5
      linarith [degreeNonneg (p := p) (dep := depInProof 3 (m + 1)) (ω := 1) (fun _ => zero_le_one)
        (Finsupp.single (succPos m) (p ^ m * G))]
    have hBle : ev K _ (placeCarrier p K r m) (homOfLEImpl m (![0, 1, 0] v) v (monomial I 1)) ∈
        submoduleDep p _ K 1 (((r : ℝ) ^ 2 + 1) * 1) :=
      hNatDegreeEqComputeDegree 1 _ zero_le_one (depIffSupport.2 fun a ha => (depIffSupport_2.1 hBeq a ha).le.trans h1.le)
    have hU : grpOver p (fun _ : EncodingVar r => m + 1) K (X (.inr (.inr (v, e)))) ^ G =
        X ⟨(.inr (.inr (v, e)), 0), Nat.succ_pos m⟩ ^ (p ^ m * G) := by
      rw [pow_mul, grpOver, aeval_X]
      simp [aevalIdentity, WittVector.coeff_mk]
    rw [hR, map_mul, map_pow, hMvPolynomialIdentity_11, ← hU, mul_assoc]
    exact Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      (mono (mulMemDep (hNatDegreeIdentity_9 _ R (by positivity) hDegreeLeMul) hBle) hbound)

end ExplicitBounds.EffectiveInequalities.RationalAbc
