import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.AuxiliaryBinaryForms.WittVectorMemMvPolynomial
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCoordinatePolynomials.ElimInrDep

open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

namespace Arithmetic.ChartVanishingPolynomial

variable {p : ℕ} {K : Type} [Field K] {m : ℕ}

private theorem finsuppEqSuccPos_3 (b : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) :
    Finsupp.weight (fun v : elimInr (depInProof 2 (m + 1)) => if v.1 = (0, 0) then 1 else 0) b =
      b ⟨(0, 0), Nat.succ_pos m⟩ := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finset.sum_eq_single ⟨(0, 0), Nat.succ_pos m⟩]
  · simp
  · intro v _ hvImpl
    rw [ite_eq_right_iff.2 fun h => absurd (Subtype.ext h) hvImpl]
    simp
  · intro h
    simp [Finsupp.notMem_support_iff.1 h]

private theorem aevalIdentityMembership_14 {u : elimInr (depInProof 2 (m + 1)) → ℤ} {c : ℕ → ℤ}
    (hle : ∀ j (hj : j < m + 1), u ⟨(1, j), hj⟩ ≤ c j) (j : ℕ) :
    (aevalIdentity p (depInProof 2 (m + 1)) K 1).coeff j ∈ (WittVectorDegrees.mvPolynomialInProof_14 K u).F (c j) := by
  simp only [aevalIdentity, WittVector.coeff_mk]
  split_ifs with hj
  · exact WittVectorDegrees.monotoneMvPolynomial u (hle j hj) (WittVectorDegrees.mvPolynomialMembership_2 u _)
  · exact zero_mem _

private theorem mvPolynomialSuccPos [Fact p.Prime] (e : ℕ) {u : elimInr (depInProof 2 (m + 1)) → ℤ} {δ : ℤ}
    (hδ : 0 ≤ δ)
    (hle : ∀ j (hj : j < m + 1), 0 < j → u ⟨(0, j), hj⟩ ≤ δ * (p : ℤ) ^ j) :
    WittVectorDegrees.AnalyticAtCondition (WittVectorDegrees.mvPolynomialInProof_14 K u) (u ⟨(0, 0), Nat.succ_pos m⟩ + e * δ) m
      (WittVector.teichmuller p (X ⟨(0, 0), Nat.succ_pos m⟩ : idealMvPowerSeries K (depInProof 2 (m + 1))) *
        WittVectorDegrees.wittVector_7 p (aevalIdentity p (depInProof 2 (m + 1)) K 0).coeff ^ e) :=
  have honeImpl : WittVectorDegrees.AnalyticAtCondition (WittVectorDegrees.mvPolynomialInProof_14 K u) δ m (WittVectorDegrees.wittVector_7 p (aevalIdentity p (depInProof 2 (m + 1)) K 0).coeff) :=
    fun j _ => wittVectorMemMvPolynomial 0 (c := fun j => δ * (p : ℤ) ^ j) (by simpa using hδ) hle j
  (WittVectorDegrees.AnalyticAtCondition.lamWittVector (WittVectorDegrees.mvPolynomialMembership_2 u _)).mul (honeImpl.pow e)

private theorem finsuppBound_15 [Fact p.Prime] (e : ℕ) {u ω : elimInr (depInProof 2 (m + 1)) → ℤ}
    (hOneBound_24 : ∀ j (hj : j < m + 1),
      (WittVector.teichmuller p (X ⟨(0, 0), Nat.succ_pos m⟩ : idealMvPowerSeries K (depInProof 2 (m + 1))) *
        WittVectorDegrees.wittVector_7 p (aevalIdentity p (depInProof 2 (m + 1)) K 0).coeff ^ e).coeff j ∈
        (WittVectorDegrees.mvPolynomialInProof_14 K u).F (ω ⟨(0, j), hj⟩))
    (hOneBound_31 : ∀ j (hj : j < m + 1),
      (aevalIdentity p (depInProof 2 (m + 1)) K 1).coeff j ∈ (WittVectorDegrees.mvPolynomialInProof_14 K u).F (ω ⟨(1, j), hj⟩))
    (a : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) :
    ∀ b ∈ (chartImpl p K m e (monomial a 1)).support, Finsupp.weight u b ≤ Finsupp.weight ω a := by
  rw [chartImpl, DepWittVectorTheory.aevalIdentityIdentity (dep := depInProof 2 (m + 1)) (l := 0) (Nat.succ_pos m)]
  refine finsuppBound_9 (fun v => ?_) a
  obtain ⟨⟨l, j⟩, hj⟩ := v
  fin_cases l
  · exact hOneBound_24 j hj
  · exact hOneBound_31 j hj

private theorem succPosLeMul [Fact p.Prime] (s : ℤ) (e : ℕ)
    (a : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) :
    ∀ b ∈ (chartImpl p K m e (monomial a 1)).support,
      s * b ⟨(0, 0), Nat.succ_pos m⟩ ≤ s * mapDomainEqDegree p a 0 := by
  intro b hb
  let u : elimInr (depInProof 2 (m + 1)) → ℤ := fun v => s * ((if v.1 = (0, 0) then 1 else 0 : ℕ) : ℤ)
  have hOneBound_24 := mvPolynomialSuccPos (p := p) (K := K) e (u := u) le_rfl fun j _ hMulLeAdd => by
    simp [u, hMulLeAdd.ne']
  have finrankInProof_23 := finsuppBound_15 (u := u)
    (ω := fun v => s * ((if v.1.1 = 0 then p ^ v.1.2 else 0 : ℕ) : ℤ)) e
    (fun j hj => by simpa [u] using hOneBound_24 j (Nat.lt_succ_iff.mp hj))
    (fun j hj => by
      simpa [u] using
        aevalIdentityMembership_14 (m := m) (u := u) (c := fun _ => 0) (fun j hj => by simp [u]) j)
    a b hb
  rwa [finsuppIdentity_42, finsuppIdentity_42, finsuppEqSuccPos_3] at finrankInProof_23

private theorem mulBoundInProof_276 [Fact p.Prime] (s : ℤ) (e : ℕ)
    (a : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) :
    ∀ b ∈ (chartImpl p K m e (monomial a 1)).support, s * mapDomainEqDegree p b 1 ≤ s * mapDomainEqDegree p a 1 := by
  intro b hb
  let u : elimInr (depInProof 2 (m + 1)) → ℤ := fun v => s * ((if v.1.1 = 1 then p ^ v.1.2 else 0 : ℕ) : ℤ)
  have hOneBound_24 := mvPolynomialSuccPos (p := p) (K := K) e (u := u) le_rfl fun j _ _ => by simp [u]
  have finrankInProof_23 := finsuppBound_15 (u := u) (ω := u) e
    (fun j hj => by simpa [u] using hOneBound_24 j (Nat.lt_succ_iff.mp hj))
    (fun j hj => by
      simpa [u] using aevalIdentityMembership_14 (m := m) (u := u) (c := fun j => s * (p : ℤ) ^ j)
        (fun j hj => by simp [u]) j) a b hb
  rwa [finsuppIdentity_42, finsuppIdentity_42] at finrankInProof_23

private theorem mulBoundInProof_373 [Fact p.Prime] (a : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) :
    ∀ b ∈ (chartImpl p K m 1 (monomial a 1)).support, mapDomainEqDegree p b 0 ≤ 2 * mapDomainEqDegree p a 0 := by
  intro b hb
  let u : elimInr (depInProof 2 (m + 1)) → ℤ := fun v => ((if v.1.1 = 0 then p ^ v.1.2 else 0 : ℕ) : ℤ)
  have hOneBound_24 := mvPolynomialSuccPos (p := p) (K := K) 1 (u := u) zero_le_one fun j _ _ => by simp [u]
  have finrankInProof_23 := finsuppBound_15 (u := u)
    (ω := fun v => 2 * ((if v.1.1 = 0 then p ^ v.1.2 else 0 : ℕ) : ℤ)) 1
    (fun j hj => by simpa [u] using hOneBound_24 j (Nat.lt_succ_iff.mp hj))
    (fun j hj => by
      simpa [u] using
        aevalIdentityMembership_14 (m := m) (u := u) (c := fun _ => 0) (fun j hj => by simp [u]) j)
    a b hb
  rw [finsuppIdentity_42, WittVectorDegrees.finsuppIdentity_2] at finrankInProof_23
  unfold mapDomainEqDegree
  exact_mod_cast finrankInProof_23

private theorem finsuppWeightBound_2 [Fact p.Prime] [CharP K p] (e : ℕ) (a : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) :
    ∀ b ∈ (chartImpl p K m e (monomial a 1)).support, finsuppWeight_5 p m b ≤ finsuppWeight_5 p m a := by
  intro b hb
  let u : elimInr (depInProof 2 (m + 1)) → ℤ := fun v => ((v.1.2 * p ^ v.1.2 : ℕ) : ℤ)
  have hm := WittVectorDegrees.monotoneMvPolynomial (R := K) u
  have honeImpl : WittVectorDegrees.CoeffCondition_3 (WittVectorDegrees.mvPolynomialInProof_14 K u) 0 m (WittVectorDegrees.wittVector_7 p (aevalIdentity p (depInProof 2 (m + 1)) K 0).coeff) :=
    fun j _ => by
      simpa using wittVectorMemMvPolynomial (dep := depInProof 2 (m + 1)) 0 (c := fun j => j * (p : ℤ) ^ j)
        (by simp) (fun j hj _ => by simp [u]) j
  have hWittVectorIdentity_3 : WittVectorDegrees.CoeffCondition_3 (WittVectorDegrees.mvPolynomialInProof_14 K u) 0 m
      (WittVector.teichmuller p (X ⟨(0, 0), Nat.succ_pos m⟩ : idealMvPowerSeries K (depInProof 2 (m + 1)))) :=
    WittVectorDegrees.AnalyticAtCondition.toR hm
      (WittVectorDegrees.AnalyticAtCondition.lamWittVector (by simpa [u] using WittVectorDegrees.mvPolynomialMembership_2 (R := K) u ⟨(0, 0), Nat.succ_pos m⟩))
  have hOneBound_24 := WittVectorDegrees.CoeffCondition_3.mul hm hWittVectorIdentity_3 (WittVectorDegrees.CoeffCondition_3.pow hm honeImpl e)
  have finrankInProof_23 := finsuppBound_15 (u := u) (ω := u) e
    (fun j hj => by simpa [u] using hOneBound_24 j (Nat.lt_succ_iff.mp hj))
    (fun j hj => aevalIdentityMembership_14 (m := m) (u := u) (c := fun j => ((j * p ^ j : ℕ) : ℤ))
      (fun j hj => le_rfl) j) a b hb
  rw [WittVectorDegrees.finsuppIdentity_2, WittVectorDegrees.finsuppIdentity_2] at finrankInProof_23
  exact_mod_cast finrankInProof_23

theorem chartMonomialMulBound : PrimeCharPCondition_97 := by
  intro p _ K _ _ m e a
  refine ⟨fun b hb => ⟨?_, ?_, finsuppWeightBound_2 e a b hb⟩, fun b hb => ?_⟩
  · have hle := succPosLeMul 1 e a b hb
    have hgeImpl := succPosLeMul (-1) e a b hb
    omega
  · have hle := mulBoundInProof_276 1 e a b hb
    have hgeImpl := mulBoundInProof_276 (-1) e a b hb
    omega
  ·
    have hgeImpl := succPosLeMul (-1) 1 a b hb
    have htwImpl := mulBoundInProof_373 a b hb
    omega

end Arithmetic.ChartVanishingPolynomial
