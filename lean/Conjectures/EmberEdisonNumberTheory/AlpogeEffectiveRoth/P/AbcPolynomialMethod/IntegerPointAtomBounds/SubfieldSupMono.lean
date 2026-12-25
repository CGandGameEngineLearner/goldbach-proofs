import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.IntegerPointAtomBounds.MvPolynomialPrimeCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.EffectiveSubspaceTheorem.ElimInrDep
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.NumberFieldAtomBounds.DepWittVector
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.DerivativeIdealElimination.GrpOver

section

noncomputable section
namespace ExplicitBounds.DepZMODTheory
open scoped NNReal BigOperators
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

variable {ι κ φ : Type} {n s : ℕ} {p : ℕ} [Fact p.Prime]

private theorem subfieldInProof_127 {γ : ℝ} {Q : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι => n}
    (hQ : Q ∈ submoduleDep p _ _ 1 γ) :
    subfieldInProof_20 (κ := κ) (φ := φ) (s := s) p n Q ∈ submoduleDep p (depthInProof_3 ι κ φ n s) _ 1 γ :=
  SigDepTheory.renameMemSubmoduleDep (dep := depthInProof_3 ι κ φ n s) (φ := Sum.inl) (fun _ => rfl) hQ

private theorem grpOverMemSubmoduleDep_3 [Finite ι] (hn : 0 < n) {k : ℕ} {P : MvPolynomial ι (ResidueGeometry.PrimeFieldClosure p)}
    (hP : P.totalDegree ≤ k) :
    grpOver p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p) P ∈ submoduleDep p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p) 1 k := by
  classical
  cases nonempty_fintype ι
  rw [← sum_homogeneousComponent P, map_sum]
  refine Submodule.sum_mem _ fun δ hδ => depIffSupport.2 fun a ha => ?_
  rw [depIffSupport_2.1 (grpOverMemSubmoduleDep (fun _ => hn) (homogeneousComponent_isHomogeneous δ P)) a ha]
  exact_mod_cast (Finset.mem_range_succ_iff.1 hδ).trans hP

private theorem monomialMemDep_4 [Finite ι] [Finite κ] (ρ : κ → MvPolynomial ι ℤ) {k : ℕ}
    (hρ : ∀ c, (ρ c).totalDegree ≤ k) (hn : 0 < n) (B : ProjectiveVarietiesCondition fun _ : κ => n) :
    ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : κ => n)
        (fun c => aeval (aevalIdentity p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p)) (ρ c)) (monomial B 1) ∈
      submoduleDep p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p) 1 (k * asIdealEqP p 1 B) := by
  classical
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hu (l : ι) : WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (fun _ : ι => m + 1) (ResidueGeometry.PrimeFieldClosure p) (m + 1) Finset.univ)
      1 m (aevalIdentity p (fun _ : ι => m + 1) (ResidueGeometry.PrimeFieldClosure p) l) := by
    simpa using depMembership_3 (p := p) (dep := fun _ : ι => m + 1) (K := ResidueGeometry.PrimeFieldClosure p)
      (n := m + 1) Finset.univ l m
  have hz (c : κ) : WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (fun _ : ι => m + 1) (ResidueGeometry.PrimeFieldClosure p) (m + 1) Finset.univ)
      (k : ℤ) m (aeval (aevalIdentity p (fun _ : ι => m + 1) (ResidueGeometry.PrimeFieldClosure p)) (ρ c)) := by
    simpa using ArithmeticAllDegreesFormCondition.totalDegreeAeval (SigDepTheory.monotoneDep (p := p)) zero_le_one hu (hρ c)
  refine SigDepTheory.depMemSubmoduleDep (fun _ => le_rfl) hz (depIffSupport.2 fun a ha => ?_)
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]

theorem subfieldSupMono : MvPolynomialPrimeCondition_9 := by
  intro ι κ φ _ _ _ n s k ρ u p _ hn hρ hu
  refine ⟨fun j hj f => subfieldInProof_127 (grpOverMemSubmoduleDep_3 hn ?_),
    fun B => subfieldInProof_127 (monomialMemDep_4 ρ hρ hn B)⟩
  exact (Finset.sup_mono (support_map_subset _ _)).trans (hu j hj f)

end ExplicitBounds.DepZMODTheory
