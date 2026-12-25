import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.PowerBasisCoordinates.ArithmeticNullCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCoordinatePolynomials.PderivEqZero
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCoordinatePolynomials.ElimInrDep

section

noncomputable section

namespace ExplicitBounds.DiscrNeZeroZsmulEqMulTheory

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

def wittVectorAevalIdentity_2 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (ι : Type) (d n : ℕ)
    (c : Fin d → Fin d → WittVector p K) :
    idealMvPowerSeries K (fun _ : ι × Fin d => n) →ₐ[K] idealMvPowerSeries K (fun _ : ι × Fin d => n) :=
  ev K (fun _ : ι × Fin d => n) (fun q => ∑ a : Fin d,
    WittVector.map (C : K →+* idealMvPowerSeries K (fun _ : ι × Fin d => n)) (c q.2 a) *
      aevalIdentity p (fun _ : ι × Fin d => n) K (q.1, a))

section depInProof_171

variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {σ : Type} {dep : σ → ℕ}

private def depInProof_105 (ω : σ → ℝ) (s : ℝ) : WittVectorDegrees.MulCompatibleAddSubgroups (idealMvPowerSeries K dep) where
  F γ := (submoduleDep_2 p dep K ω (s * γ)).toAddSubgroup
  one := by simpa using powMemDep_2 (zero_mem (submoduleDep_2 p dep K ω 0)) 0
  mul ha hb := by simpa [mul_add] using mulMemDep_3 ha hb

variable {p}

private theorem depMembership_12 (ω : σ → ℝ) (v : elimInr dep) :
    (X v : idealMvPowerSeries K dep) ∈ submoduleDep_2 p dep K ω (ω v.1.1 * natDegreeBound p v) := by
  simp [depIffSupport_2, support_X, asIdealEqP, Finsupp.weight_single]

private theorem depMemSubmoduleDep_12 (ω : σ → ℝ) (x : K) : (C x : idealMvPowerSeries K dep) ∈ submoduleDep_2 p dep K ω 0 := by
  rw [depIffSupport_2]
  intro a ha
  rw [C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), asIdealEqP, map_zero]

private theorem depIffSubmoduleDep_3 {ω : σ → ℝ} {s : ℝ} {γ : ℤ} {x : idealMvPowerSeries K dep} :
    x ∈ (depInProof_105 p ω s).F γ ↔ x ∈ submoduleDep_2 p dep K ω (s * γ) := Iff.rfl

end depInProof_171

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {d n : ℕ}

private theorem submoduleDepMembership_19 (c : Fin d → Fin d → WittVector p K) (ω : ι → ℝ)
    (v : elimInr fun _ : ι × Fin d => n) :
    wittVectorAevalIdentity_2 p K ι d n c (X v) ∈
      submoduleDep_2 p (fun _ : ι × Fin d => n) K (fun q => ω q.1) (ω v.1.1.1 * natDegreeBound p v) := by
  let Φ := depInProof_105 p (dep := fun _ : ι × Fin d => n) (K := K) (fun q => ω q.1)
    (ω v.1.1.1 * (p / p ^ n))
  have hdegImpl (j : ℕ) : ω v.1.1.1 * (p / p ^ n) * ((1 * (p : ℤ) ^ j : ℤ) : ℝ) =
      ω v.1.1.1 * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
    push_cast
    ring
  have huni (a : Fin d) : WittVectorDegrees.AnalyticAtCondition Φ 1 v.1.2 (aevalIdentity p (fun _ : ι × Fin d => n) K (v.1.1.1, a)) := by
    intro j _
    rw [depIffSubmoduleDep_3, hdegImpl]
    simp only [aevalIdentity, WittVector.coeff_mk]
    split_ifs with h
    · exact depMembership_12 (dep := fun _ : ι × Fin d => n) _ ⟨((v.1.1.1, a), j), h⟩
    · exact zero_mem _
  have hC (x : K) : algebraMap K (idealMvPowerSeries K fun _ : ι × Fin d => n) x ∈ Φ.F 0 := by
    rw [depIffSubmoduleDep_3, Int.cast_zero, mul_zero, algebraMap_eq]
    exact depMemSubmoduleDep_12 _ x
  have mulLeAdd := WittVectorDegrees.AnalyticAtCondition.arithmeticActionImpl hC c huni v.1.1.2 v.1.2 le_rfl
  rw [depIffSubmoduleDep_3, hdegImpl] at mulLeAdd
  rw [wittVectorAevalIdentity_2, depEqCoeff]
  exact mulLeAdd

theorem monomialMemSubmoduleDep_2 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type)
    (d n : ℕ) (c : Fin d → Fin d → WittVector p K) (ω : ι → ℝ) (a : ProjectiveVarietiesCondition (fun _ : ι × Fin d => n)) :
    wittVectorAevalIdentity_2 p K ι d n c (monomial a 1) ∈
      submoduleDep_2 p (fun _ : ι × Fin d => n) K (fun q => ω q.1) (asIdealEqP p (fun q => ω q.1) a) := by
  induction a using Finsupp.induction with
  | zero => simpa [asIdealEqP] using depMemSubmoduleDep_12 (p := p) (dep := fun _ : ι × Fin d => n) _ (1 : K)
  | single_add v k a _ _ ih =>
    rw [← one_mul (1 : K), ← monomial_mul_monomial, ← X_pow_eq_monomial, map_mul, map_pow, mLeAdd]
    convert mulMemDep_3 (powMemDep_2 (submoduleDepMembership_19 c ω v) k) ih using 2
    simp [asIdealEqP, Finsupp.weight_single]

theorem wittVectorIdentity_75 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (d n : ℕ)
    (c : Fin d → Fin d → WittVector p K) (S : Type) [CommRing S] [Algebra K S]
    (z : Pt p (ι × Fin d) S) :
    (ev K (fun _ : ι × Fin d => n) z).comp (wittVectorAevalIdentity_2 p K ι d n c) =
      ev K (fun _ : ι × Fin d => n)
        (fun q => ∑ a : Fin d, WittVector.map (algebraMap K S) (c q.2 a) * z (q.1, a)) := by
  rw [wittVectorAevalIdentity_2]
  have hmapImpl (Q : idealMvPowerSeries K (fun _ : ι × Fin d => n)) := subfieldIdentity (ev K (fun _ : ι × Fin d => n) z)
    (fun q => ∑ a : Fin d, WittVector.map (C : K →+* idealMvPowerSeries K (fun _ : ι × Fin d => n)) (c q.2 a) *
      aevalIdentity p (fun _ : ι × Fin d => n) K (q.1, a)) Q
  refine (AlgHom.ext hmapImpl).trans (evalIdentity_5 fun q => ?_)
  simp only [Pt.map, map_sum, map_mul]
  refine Finset.sum_congr rfl fun a _ => congr_arg₂ (· * ·) ?_
    (wittVectorIdentity_2 (K := K) (dep := fun _ : ι × Fin d => n) z (q.1, a))
  congr 1
  ext i
  simp [WittVector.map_coeff]

theorem grpOverIdentity_28 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ι : Type)
    (d n : ℕ) (c : Fin d → Fin d → WittVector p K) (q : ι × Fin d) :
    wittVectorAevalIdentity_2 p K ι d n c (grpOver p (fun _ : ι × Fin d => n) K (X q)) =
      grpOver p (fun _ : ι × Fin d => n) K
        (∑ a : Fin d, C (((c q.2 a).coeff 0) ^ p ^ (n - 1)) * X (q.1, a)) := by
  have hzeroImpl : wittVectorAevalIdentity_2 p K ι d n c ((aevalIdentity p (fun _ : ι × Fin d => n) K q).coeff 0) =
      ∑ a : Fin d, C ((c q.2 a).coeff 0) * (aevalIdentity p (fun _ : ι × Fin d => n) K (q.1, a)).coeff 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [aevalIdentity]
    · rw [DepWittVectorTheory.aevalIdentityIdentity hn, wittVectorAevalIdentity_2, depEqCoeff]
      dsimp only [DepWittVectorTheory.elimInrDep_4]
      rw [← WittVector.constantCoeff_apply, map_sum]
      simp only [map_mul, WittVector.constantCoeff_apply, WittVector.map_coeff]
  simp only [grpOver, aeval_X, map_pow, hzeroImpl, sum_pow_char_pow, map_sum, map_mul, mul_pow, aeval_C,
    algebraMap_eq]

end ExplicitBounds.DiscrNeZeroZsmulEqMulTheory
