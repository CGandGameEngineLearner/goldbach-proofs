import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GradedOperatorSlices.ArithmeticCondition

open scoped BigOperators NNReal
noncomputable section
namespace Arithmetic.AbcPolynomialMethod
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem MvPolynomial
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (intermediateFieldAlgebraicClosure MatrixMvPolynomialMatrixZeroLocus IdealIndRenameBindData fIff aevalEqZero_3)
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials (ProjectiveVarietiesCondition elimInr idealMvPowerSeries submoduleDep_5 DualSubmoduleDepCarrier natDegreeEqPolynomial finsuppWeight submoduleDep_10 submoduleDep_9 DepSurjSurjectiveDepData submoduleDep_6 submoduleDep_4 valuationLtOne_2 wittVector_2)

section Degrees
variable {p : ℕ} {ι : Type} {dep : ι → ℕ}

private theorem elimInrIdentity [Fintype ι] [DecidableEq ι] (ω : ι → ℝ) (a : ProjectiveVarietiesCondition dep) :
    finsuppWeight p ω a = ∑ l, ω l * finsuppWeight p (valuationLtOne_2 {l}) a := by
  simp only [finsuppWeight, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.sum_eq_single β.1.1 (fun l _ hl => by simp [valuationLtOne_2, Ne.symm hl]) (by simp)]
  simp only [valuationLtOne_2, Finset.mem_singleton, ↓reduceIte, nsmul_eq_mul]
  ring

private theorem finsuppWeightNonneg (a : ProjectiveVarietiesCondition dep) : 0 ≤ finsuppWeight p 1 a := by
  simp only [finsuppWeight, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, nsmul_eq_mul]
  exact Finset.sum_nonneg fun β _ => by positivity

private theorem finsuppWeightPos_2 [Fact p.Prime] {a : ProjectiveVarietiesCondition dep} (ha : a ≠ 0) : 0 < finsuppWeight p 1 a := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  simp only [finsuppWeight, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, nsmul_eq_mul]
  obtain ⟨β, hβ⟩ := Finsupp.support_nonempty_iff.2 ha
  refine Finset.sum_pos (fun β hβ => ?_) ⟨β, hβ⟩
  have : 0 < a β := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hβ)
  positivity

private theorem mulMemSubmoduleDep_10 {K : Type} [CommRing K] {N : ℝ} (φ : idealMvPowerSeries K dep) {g : idealMvPowerSeries K dep}
    (hg : g ∈ submoduleDep_9 p dep K 1 N) : φ * g ∈ submoduleDep_9 p dep K 1 N := by
  have hs : IsUpperSet {a : ProjectiveVarietiesCondition dep | N ≤ finsuppWeight p 1 a} := fun a b hab ha => by
    obtain ⟨c, rfl⟩ := exists_add_of_le hab
    change N ≤ finsuppWeight p 1 (a + c)
    simp only [finsuppWeight, map_add]
    exact (show N ≤ finsuppWeight p 1 a from ha).trans (le_add_of_nonneg_right (finsuppWeightNonneg c))
  exact (restrictSupportIdeal K _ hs).mul_mem_left φ hg

private theorem gMemSubmoduleDep [Fact p.Prime] {K : Type} [CommRing K] {N : ℝ} {u g : idealMvPowerSeries K dep}
    (hu : constantCoeff u = 1) (h : u * g ∈ submoduleDep_9 p dep K 1 N) : g ∈ submoduleDep_9 p dep K 1 N := by
  classical
  rw [submoduleDep_9, mem_restrictSupport_iff] at h ⊢
  by_contra hNeInProof
  obtain ⟨a, ha, haN⟩ := Set.not_subset.1 hNeInProof
  obtain ⟨c, hc, hminImpl⟩ := (g.support.filter fun a => finsuppWeight p 1 a < N).exists_min_image (finsuppWeight p 1)
    ⟨a, Finset.mem_filter.2 ⟨ha, lt_of_not_ge haN⟩⟩
  obtain ⟨hcg, cardInProof_126⟩ := Finset.mem_filter.1 hc
  have h0 : (u * g).coeff c = 0 := by
    by_contra h1
    exact absurd (h (mem_support_iff.2 h1)) (not_le.2 cardInProof_126)
  rw [coeff_mul, Finset.sum_eq_single (0, c)] at h0
  · rw [← constantCoeff_eq, hu, one_mul] at h0
    exact mem_support_iff.1 hcg h0
  · rintro ⟨x, y⟩ hxy hne'
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hxy
    have hx : x ≠ 0 := by
      rintro rfl
      exact hne' (by simp_all)
    by_cases hy : g.coeff y = 0
    · rw [hy, mul_zero]
    · have haddImpl : finsuppWeight p 1 (x + y) = finsuppWeight p 1 x + finsuppWeight p 1 y := map_add (Finsupp.weight _) x y
      have hlt : finsuppWeight p 1 y < finsuppWeight p 1 c := by
        rw [← hxy]
        change finsuppWeight p 1 y < finsuppWeight p 1 (x + y)
        linarith [finsuppWeightPos_2 (p := p) hx]
      exact absurd (hminImpl y (Finset.mem_filter.2 ⟨mem_support_iff.2 hy, hlt.trans cardInProof_126⟩))
        (not_le.2 hlt)
  · intro h'
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add c)) h'

variable [Fintype ι] [DecidableEq ι]

private theorem depIdentity_98 (ω : ι → ℝ) (t : elimInr dep → ℕ) :
    depInProof_31 p ω t = ∑ l, ω l * ∑ β ∈ aevalEqZero_3 dep {l}, elimInrDep_5 p t β := by
  simp only [depInProof_31, aevalEqZero_3, Finset.mul_sum, Finset.mem_singleton]
  rw [← Finset.sum_fiberwise Finset.univ (fun β : elimInr dep => β.1.1)]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun β hβ => ?_
  rw [(Finset.mem_filter.1 hβ).2]

private theorem finsuppWeightIdentity_7 {a : ProjectiveVarietiesCondition dep} {t : elimInr dep → ℕ}
    (h : ∀ l, finsuppWeight p (valuationLtOne_2 {l}) a = ∑ β ∈ aevalEqZero_3 dep {l}, elimInrDep_5 p t β) (ω : ι → ℝ) :
    finsuppWeight p ω a = depInProof_31 p ω t := by
  rw [elimInrIdentity, depIdentity_98]
  exact Finset.sum_congr rfl fun l _ => by rw [h l]

private theorem depIdentity_76 (T : Finset ι) (t : elimInr dep → ℕ) :
    depInProof_31 p (valuationLtOne_2 T) t = ∑ β ∈ aevalEqZero_3 dep T, elimInrDep_5 p t β := by
  simp [depInProof_31, aevalEqZero_3, valuationLtOne_2, Finset.sum_filter]
end Degrees

section DepSubalgebraEndDegreeDepData
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {Z : PrimeDepElimInrDepData p dep} {h : ℕ}

private def depInProof_55 (ρ : Z.DepSubalgebraEndDegreeDepData h) (f : Module.Dual (intermediateFieldAlgebraicClosure p) Z.N.toSubmoduleSystem.W) (v : Z.N.toSubmoduleSystem.W) :
    idealMvPowerSeries (intermediateFieldAlgebraicClosure p) dep :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange (fun g : Z.N.toSubmoduleSystem.subalgebraEnd => f (g.1 v)) (by simp) ρ.π)

private theorem depIdentity_86 (ρ : Z.DepSubalgebraEndDegreeDepData h) (f : Module.Dual (intermediateFieldAlgebraicClosure p) Z.N.toSubmoduleSystem.W)
    (v : Z.N.toSubmoduleSystem.W) (a : ProjectiveVarietiesCondition dep) : (depInProof_55 ρ f v).coeff a = f ((ρ.π a).1 v) := rfl

private theorem depIdentity_94 (ρ : Z.DepSubalgebraEndDegreeDepData h) (f : Module.Dual (intermediateFieldAlgebraicClosure p) Z.N.toSubmoduleSystem.W)
    (v w : Z.N.toSubmoduleSystem.W) :
    depInProof_55 ρ f (v + w) = depInProof_55 ρ f v + depInProof_55 ρ f w := by
  ext a
  simp [depIdentity_86]

private theorem depIdentity_95 (ρ : Z.DepSubalgebraEndDegreeDepData h) (f : Module.Dual (intermediateFieldAlgebraicClosure p) Z.N.toSubmoduleSystem.W) (c : intermediateFieldAlgebraicClosure p)
    (v : Z.N.toSubmoduleSystem.W) : depInProof_55 ρ f (c • v) = C c * depInProof_55 ρ f v := by
  ext a
  simp [depIdentity_86, coeff_C_mul]

private theorem depMemSubmoduleDep_25 (ρ : Z.DepSubalgebraEndDegreeDepData h) (f : Module.Dual (intermediateFieldAlgebraicClosure p) Z.N.toSubmoduleSystem.W)
    (v : Z.N.toSubmoduleSystem.W) {N : ℝ} (hN : N ≤ h) (β : elimInr dep) :
    depInProof_55 ρ f ((Z.ϱ (X β)).1 v) - X β * depInProof_55 ρ f v ∈ submoduleDep_9 p dep (intermediateFieldAlgebraicClosure p) 1 N := by
  classical
  rw [submoduleDep_9, mem_restrictSupport_iff]
  intro a ha
  by_contra hlt
  refine mem_support_iff.1 ha ?_
  have hl := congrArg (fun g : Z.N.toSubmoduleSystem.subalgebraEnd => f (g.1 v))
    (ρ.linear β a ((le_of_lt (not_le.1 hlt)).trans hN))
  simp only [Subalgebra.coe_mul, Module.End.mul_apply] at hl
  rw [coeff_sub, depIdentity_86, hl, coeff_X_mul']
  by_cases hβ : a β = 0
  · simp [hβ]
  · simp [hβ, depIdentity_86]

private theorem depMemSubmoduleDep_28 (ρ : Z.DepSubalgebraEndDegreeDepData h) (f : Module.Dual (intermediateFieldAlgebraicClosure p) Z.N.toSubmoduleSystem.W) {N : ℝ}
    (hN : N ≤ h) (φ : idealMvPowerSeries (intermediateFieldAlgebraicClosure p) dep) :
    ∀ v, depInProof_55 ρ f ((Z.ϱ φ).1 v) - φ * depInProof_55 ρ f v ∈ submoduleDep_9 p dep (intermediateFieldAlgebraicClosure p) 1 N := by
  induction φ using MvPolynomial.induction_on with
  | C c =>
    intro v
    have hc : Z.ϱ (C c) = algebraMap (intermediateFieldAlgebraicClosure p) Z.N.toSubmoduleSystem.subalgebraEnd c := by
      rw [← MvPolynomial.algebraMap_eq]
      exact Z.ϱ.commutes c
    rw [hc, show (algebraMap (intermediateFieldAlgebraicClosure p) Z.N.toSubmoduleSystem.subalgebraEnd c).1 v = c • v from rfl, depIdentity_95,
      sub_self]
    exact zero_mem _
  | add φ ψ hφ hψ =>
    intro v
    rw [map_add, Subalgebra.coe_add, LinearMap.add_apply, depIdentity_94]
    convert add_mem (hφ v) (hψ v) using 1
    ring
  | mul_X φ β hφ =>
    intro v
    rw [map_mul, Subalgebra.coe_mul, Module.End.mul_apply]
    convert add_mem (hφ ((Z.ϱ (X β)).1 v)) (mulMemSubmoduleDep_10 φ (depMemSubmoduleDep_25 ρ f v hN β))
      using 1
    ring

private theorem depIdentity_96 {π : ∀ N : ℝ, idealMvPowerSeries (intermediateFieldAlgebraicClosure p) dep →ₗ[intermediateFieldAlgebraicClosure p] DualSubmoduleDepCarrier p dep (intermediateFieldAlgebraicClosure p) N}
    {E : (ι → ℤ) → idealMvPowerSeries (intermediateFieldAlgebraicClosure p) dep} (hd : DepSurjSurjectiveDepData p dep (intermediateFieldAlgebraicClosure p) π E) (ρ : Z.DepSubalgebraEndDegreeDepData h)
    (f : Module.Dual (intermediateFieldAlgebraicClosure p) Z.N.toSubmoduleSystem.W) {N : ℝ} (hN : N ≤ h) (hNLeP : N ≤ p) (φ : idealMvPowerSeries (intermediateFieldAlgebraicClosure p) dep)
    (v : Z.N.toSubmoduleSystem.W) : π N (depInProof_55 ρ f ((Z.ϱ φ).1 v)) = π N (φ * depInProof_55 ρ f v) := by
  rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, hd.ker N hNLeP]
  exact depMemSubmoduleDep_28 ρ f hN φ v

private theorem depMemRestrictSupport (ρ : Z.DepSubalgebraEndDegreeDepData h) (f : Module.Dual (intermediateFieldAlgebraicClosure p) Z.N.toSubmoduleSystem.W)
    {s : Set (elimInr dep → ℕ)} {x : Unit → Z.N.toSubmoduleSystem.W} (hx : x ∈ (Z.G.intermediateFieldGt s).1) {Q : Set (ProjectiveVarietiesCondition dep)}
    (hQ : ∀ a, ∀ t ∈ s, (∀ ω : ι → ℝ, finsuppWeight p ω a = depInProof_31 p ω t) → a ∈ Q) :
    depInProof_55 ρ f (x ()) ∈ restrictSupport (intermediateFieldAlgebraicClosure p) Q := by
  classical
  rw [mem_restrictSupport_iff]
  intro a ha
  by_contra fixInProof_2
  refine mem_support_iff.1 ha ?_
  have h0 : ρ.π a * Z.G.degreeOfEqMinpoly s = 0 := by
    simp only [ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.SubalgebraEndIdemSupportIdentityData.degreeOfEqMinpoly, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_eq_zero fun t _ => ?_
    split_ifs with ht
    · by_contra hNeInProof
      exact fixInProof_2 (hQ a t ht (finsuppWeightIdentity_7 (ρ.degree a t hNeInProof)))
    · rw [mul_zero]
  obtain ⟨y, -, rfl⟩ := Submodule.mem_map.1 hx
  rw [depIdentity_86]
  change f ((ρ.π a).1 ((Z.G.degreeOfEqMinpoly s).1 (y ()))) = 0
  rw [← Module.End.mul_apply, ← Subalgebra.coe_mul, h0]
  simp

private theorem depEqZero_15 {π : ∀ N : ℝ, idealMvPowerSeries (intermediateFieldAlgebraicClosure p) dep →ₗ[intermediateFieldAlgebraicClosure p] DualSubmoduleDepCarrier p dep (intermediateFieldAlgebraicClosure p) N}
    {E : (ι → ℤ) → idealMvPowerSeries (intermediateFieldAlgebraicClosure p) dep} (hd : DepSurjSurjectiveDepData p dep (intermediateFieldAlgebraicClosure p) π E) (ρ : Z.DepSubalgebraEndDegreeDepData h)
    (f : Module.Dual (intermediateFieldAlgebraicClosure p) Z.N.toSubmoduleSystem.W) {N : ℝ} (hNLeP : N ≤ p) {x : Unit → Z.N.toSubmoduleSystem.W}
    (hx : x ∈ (Z.G.intermediateFieldGt {t | N ≤ depInProof_31 p 1 t}).1) : π N (depInProof_55 ρ f (x ())) = 0 := by
  rw [← LinearMap.mem_ker, hd.ker N hNLeP]
  exact depMemRestrictSupport ρ f hx fun a t ht hat => by
    change N ≤ finsuppWeight p 1 a
    rw [hat 1]
    exact ht
end DepSubalgebraEndDegreeDepData

section CMFieldPropertiesImpl
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {π : ∀ N : ℝ, idealMvPowerSeries (intermediateFieldAlgebraicClosure p) dep →ₗ[intermediateFieldAlgebraicClosure p] DualSubmoduleDepCarrier p dep (intermediateFieldAlgebraicClosure p) N} {E : (ι → ℤ) → idealMvPowerSeries (intermediateFieldAlgebraicClosure p) dep}

private theorem mulEqZero_77 (hd : DepSurjSurjectiveDepData p dep (intermediateFieldAlgebraicClosure p) π E) {N : ℝ} (hNLeP : N ≤ p)
    (z : ι → ℤ) (T : Finset ι) (θ : ℝ) {g : idealMvPowerSeries (intermediateFieldAlgebraicClosure p) dep} (hg : g ∈ submoduleDep_10 p dep (intermediateFieldAlgebraicClosure p) (valuationLtOne_2 T) θ)
    {F : idealMvPowerSeries (intermediateFieldAlgebraicClosure p) dep}
    (hF : F ∈ submoduleDep_5 p dep (intermediateFieldAlgebraicClosure p) N) (hFMemDep : F ∈ submoduleDep_4 dep (intermediateFieldAlgebraicClosure p) (wittVector_2 p (intermediateFieldAlgebraicClosure p) z) (valuationLtOne_2 T) θ) :
    π N (E z * g) ⟨F, hF⟩ = 0 := by
  have hmem : π N (E z * g) ∈
      natDegreeEqPolynomial p dep (intermediateFieldAlgebraicClosure p) N (submoduleDep_4 dep (intermediateFieldAlgebraicClosure p) (wittVector_2 p (intermediateFieldAlgebraicClosure p) z) (valuationLtOne_2 T) θ) := by
    rw [← hd.realInProof_21 N hNLeP z T θ]
    exact Submodule.mem_map_of_mem
      (Submodule.mem_map_of_mem (f := LinearMap.mulLeft (intermediateFieldAlgebraicClosure p) (E z)) hg)
  exact (Submodule.mem_dualAnnihilator _).1 hmem ⟨F, hF⟩ hFMemDep

private theorem valueEqZero_940 (hd : DepSurjSurjectiveDepData p dep (intermediateFieldAlgebraicClosure p) π E) {N : ℝ} (hNLeP : N ≤ p)
    (τ : ι → ℝ) (hτ : ∀ l, 0 ≤ τ l) (γ : ℝ) {g : idealMvPowerSeries (intermediateFieldAlgebraicClosure p) dep} (hg : g ∈ submoduleDep_9 p dep (intermediateFieldAlgebraicClosure p) τ γ)
    {F : idealMvPowerSeries (intermediateFieldAlgebraicClosure p) dep}
    (hF : F ∈ submoduleDep_5 p dep (intermediateFieldAlgebraicClosure p) N) (hFMemSubmoduleDep : F ∈ submoduleDep_6 p dep (intermediateFieldAlgebraicClosure p) τ γ) : π N g ⟨F, hF⟩ = 0 := by
  have hmem : π N g ∈ natDegreeEqPolynomial p dep (intermediateFieldAlgebraicClosure p) N (submoduleDep_6 p dep (intermediateFieldAlgebraicClosure p) τ γ) := by
    rw [← hd.signIdentity N hNLeP τ hτ γ]
    exact Submodule.mem_map_of_mem hg
  exact (Submodule.mem_dualAnnihilator _).1 hmem ⟨F, hF⟩ hFMemSubmoduleDep

omit [Fintype ι] in
private theorem submoduleSubmoduleLeSubmoduleDep (N N' : ℝ) (K : submoduleInProof_6 (IhCases ι (ι → ℤ))) :
    submoduleSubmodule_4 p dep N N' K ≤ submoduleDep_6 p dep (intermediateFieldAlgebraicClosure p) 1 N' := by
  induction K with
  | atom l => cases l <;> exact inf_le_right
  | sup x y ihx _ => exact inf_le_left.trans ihx
  | inf x y ihx ihy => exact sup_le ihx ihy

variable {Ω : FiniteMassSubmoduleSystem.{0} (intermediateFieldAlgebraicClosure p)} {κ : ℝ} {X : MatrixMvPolynomialMatrixZeroLocus p Ω (fIff dep) κ} {P : IdealIndRenameBindData} {η : ℝ}
  {ZcImpl : FIffDepPointDepData X P η E} {h : ℕ}

private theorem submoduleDepEqZero (hd : DepSurjSurjectiveDepData p dep (intermediateFieldAlgebraicClosure p) π E) (ρ : ZcImpl.DepSubalgebraEndDegreeDepData h)
    (f : Module.Dual (intermediateFieldAlgebraicClosure p) ZcImpl.N.toSubmoduleSystem.W) {e : ℝ} (hHDvdAlgebraMap : (1 - e) * P.N ≤ h) (hNLeP : (1 - e) * P.N ≤ p)
    (hO : ZcImpl.L.lift (X.idealMvPowerSeries P) ≤ ZcImpl.G.intermediateFieldGt {t | (1 - e) * P.N ≤ depInProof_31 p 1 t})
    (hc : ∀ (ω : ι → ℝ≥0) (γ : ℝ), (∀ l, ω l ≤ 1) → ZcImpl.L.lift (sizeZMod X P (.c ω γ)) ≤
      ZcImpl.G.intermediateFieldGt {t | (γ - e) * P.N ≤ depInProof_31 p (fun l => ω l) t ∨
        (1 - e) * P.N ≤ depInProof_31 p 1 t})
    (hT : ∀ T : Finset ι, ((aevalEqZero_3 dep T).card : ℝ) * (P.Δ - 6) ≤ e * P.N)
    (K : submoduleInProof_6 (IhCases ι (ι → ℤ))) :
    K.ForAllDataInProof NatAbsMinCondition → ∀ x ∈ (K.eval ZcImpl.cardIdentity).1, ∀ F (hF : F ∈ submoduleDep_5 p dep (intermediateFieldAlgebraicClosure p) ((1 - e) * P.N)),
      F ∈ submoduleSubmodule_4 p dep P.N ((1 - e) * P.N) (K.map (negLeNegTransLt e)) →
        π _ (depInProof_55 ρ f (x ())) ⟨F, hF⟩ = 0 := by
  induction K with
  | atom l =>
    intro hK x hx F hF tagInProof_11
    cases l with
    | t z T θ =>
      have hx' : x ∈ ((ZcImpl.G.intermediateFieldGt {t | ∑ β ∈ aevalEqZero_3 dep T, (elimInrDep_5 p t β - P.Δ + 6) ≤
        θ * P.N}).subInProof_3 (ZcImpl.ϱ (E z))).1 ⊔ (ZcImpl.L.lift (X.idealMvPowerSeries P)).1 := hx
      obtain ⟨y, hy, o, ho, rfl⟩ := Submodule.mem_sup.1 hx'
      obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.1 hy
      have hFMemSubmoduleDep_2 : F ∈ submoduleDep_4 dep (intermediateFieldAlgebraicClosure p) (wittVector_2 p (intermediateFieldAlgebraicClosure p) z) (valuationLtOne_2 T) ((θ + e) * P.N) ⊓
        submoduleDep_6 p dep (intermediateFieldAlgebraicClosure p) 1 ((1 - e) * P.N) := tagInProof_11
      have hFMemDep := (Submodule.mem_inf.1 hFMemSubmoduleDep_2).1
      change π _ (depInProof_55 ρ f ((ZcImpl.ϱ (E z)).1 (w ()) + o ())) ⟨F, hF⟩ = 0
      rw [depIdentity_94, map_add, LinearMap.add_apply, depEqZero_15 hd ρ f hNLeP (hO ho),
        LinearMap.zero_apply, add_zero, depIdentity_96 hd ρ f hHDvdAlgebraMap hNLeP]
      refine mulEqZero_77 hd hNLeP z T _ ?_ hF hFMemDep
      refine depMemRestrictSupport ρ f hw fun a t ht hat => ?_
      change finsuppWeight p (valuationLtOne_2 T) a ≤ (θ + e) * P.N
      have ht' : ∑ β ∈ aevalEqZero_3 dep T, (elimInrDep_5 p t β - P.Δ + 6) ≤ θ * P.N := ht
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
        nsmul_eq_mul, nsmul_eq_mul] at ht'
      rw [hat, depIdentity_76]
      have hTe := hT T
      rw [mul_sub] at hTe
      rw [add_mul]
      linarith
    | c ω γ =>
      have hFMemSubmoduleDep_2 : F ∈ submoduleDep_6 p dep (intermediateFieldAlgebraicClosure p) (fun l => (ω l : ℝ)) ((γ - e) * P.N) ⊓
        submoduleDep_6 p dep (intermediateFieldAlgebraicClosure p) 1 ((1 - e) * P.N) := tagInProof_11
      have hSubmoduleIdentity_121 := (Submodule.mem_inf.1 hFMemSubmoduleDep_2).1
      have hg := depMemRestrictSupport ρ f (hc ω γ hK hx) (Q := {a | (γ - e) * P.N ≤
        finsuppWeight p (fun l => (ω l : ℝ)) a} ∪ {a | (1 - e) * P.N ≤ finsuppWeight p 1 a}) fun a t ht hat => by
          rcases ht with ht | ht
          · exact Or.inl (show (γ - e) * P.N ≤ finsuppWeight p (fun l => (ω l : ℝ)) a by rw [hat]; exact ht)
          · exact Or.inr (show (1 - e) * P.N ≤ finsuppWeight p 1 a by rw [hat]; exact ht)
      rw [restrictSupport_eq_span, Set.image_union, Submodule.span_union, ← restrictSupport_eq_span,
        ← restrictSupport_eq_span] at hg
      obtain ⟨g, hg, g', hg', hgg⟩ := Submodule.mem_sup.1 hg
      have hHgIdentity : π ((1 - e) * P.N) g' = 0 := by
        rw [← LinearMap.mem_ker, hd.ker _ hNLeP]
        exact hg'
      rw [← hgg, map_add, hHgIdentity, add_zero]
      exact valueEqZero_940 hd hNLeP _ (fun l => (ω l).2) _ hg hF hSubmoduleIdentity_121
  | sup x y ihx ihy =>
    intro hK v hvImpl F hF tagInProof_11
    have hv' : v ∈ (x.eval ZcImpl.cardIdentity).1 ⊔ (y.eval ZcImpl.cardIdentity).1 := hvImpl
    have hFMemSubmoduleDep_2 : F ∈ submoduleSubmodule_4 p dep P.N ((1 - e) * P.N) (x.map (negLeNegTransLt e)) ⊓
      submoduleSubmodule_4 p dep P.N ((1 - e) * P.N) (y.map (negLeNegTransLt e)) := tagInProof_11
    obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.mem_sup.1 hv'
    change π _ (depInProof_55 ρ f (v₁ () + v₂ ())) ⟨F, hF⟩ = 0
    rw [depIdentity_94, map_add, LinearMap.add_apply,
      ihx hK.1 v₁ hv₁ F hF (Submodule.mem_inf.1 hFMemSubmoduleDep_2).1,
      ihy hK.2 v₂ hv₂ F hF (Submodule.mem_inf.1 hFMemSubmoduleDep_2).2, add_zero]
  | inf x y ihx ihy =>
    intro hK v hvImpl F hF tagInProof_11
    have hv' : v ∈ (x.eval ZcImpl.cardIdentity).1 ⊓ (y.eval ZcImpl.cardIdentity).1 := hvImpl
    have hFMemSubmoduleDep_2 : F ∈ submoduleSubmodule_4 p dep P.N ((1 - e) * P.N) (x.map (negLeNegTransLt e)) ⊔
      submoduleSubmodule_4 p dep P.N ((1 - e) * P.N) (y.map (negLeNegTransLt e)) := tagInProof_11
    obtain ⟨F₁, hF₁, F₂, hF₂, rfl⟩ := Submodule.mem_sup.1 hFMemSubmoduleDep_2
    have h₁ := submoduleSubmoduleLeSubmoduleDep _ _ _ hF₁
    have h₂ := submoduleSubmoduleLeSubmoduleDep _ _ _ hF₂
    rw [show (⟨F₁ + F₂, hF⟩ : submoduleDep_5 p dep (intermediateFieldAlgebraicClosure p) ((1 - e) * P.N)) = ⟨F₁, h₁⟩ + ⟨F₂, h₂⟩ from rfl,
      map_add, ihx hK.1 v (Submodule.mem_inf.1 hv').1 F₁ h₁ hF₁,
      ihy hK.2 v (Submodule.mem_inf.1 hv').2 F₂ h₂ hF₂, add_zero]
end CMFieldPropertiesImpl

theorem scaleSignIdentity : ArithmeticCondition_420 := by
  intro scale signIdentity p _ ι _ _ dep n a e σ S ρ z K U hK hLamEqZero hU hUK c hc
  obtain ⟨h80, h8Impl, h2, zModCastHom_3, -, -, hPowEqLeTrans_2, -⟩ := scale _ n a e σ _ S.sizes rfl
  obtain ⟨-, -, -, hO, hCutEqMin⟩ := signIdentity p ι dep n a e σ S
  obtain ⟨π, hd⟩ := S.dist
  set P := distBound_6 (Fintype.card (elimInr dep)) n a e σ
  have hb : (1 : ℝ) ≤ Fintype.card (elimInr dep) := by exact_mod_cast S.sizes.blocks
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast S.sizes.order
  have he := S.sizes.completionIdentity
  have hbnImpl : (1 : ℝ) ≤ Fintype.card (elimInr dep) * n := one_le_mul_of_one_le_of_one_le hb hn
  have hσ : 1 ≤ σ := by linarith
  have inlInr : 0 ≤ P.N := by linarith
  have heN : 0 ≤ e * P.N := mul_nonneg he.1.le inlInr
  have hN1 : (1 - e) * P.N ≤ P.N := by linarith [sub_mul 1 e P.N]
  have hNLeP : (1 - e) * P.N ≤ p := by linarith [S.prime, le_self_pow₀ hσ (by norm_num : (3 : ℕ) ≠ 0)]
  have hHDvdAlgebraMap : (1 - e) * P.N ≤ (⌈P.N⌉₊ : ℕ) := hN1.trans (Nat.le_ceil _)
  have hT : ∀ T : Finset ι, ((aevalEqZero_3 dep T).card : ℝ) * (P.Δ - 6) ≤ e * P.N := fun T => by
    have hcard : ((aevalEqZero_3 dep T).card : ℝ) ≤ Fintype.card (elimInr dep) := by
      exact_mod_cast Finset.card_le_univ _
    have hValueNonneg_26 : 0 ≤ P.Δ := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hcard hValueNonneg_26, (aevalEqZero_3 dep T).card.cast_nonneg (α := ℝ)]
  rw [eq_bot_iff, Sub.xMembership_4]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
  rw [Sub.subIff_3]
  funext u
  change (ρ.π c).1 (x ()) = 0
  rw [← Module.forall_dual_apply_eq_zero_iff (intermediateFieldAlgebraicClosure p)]
  intro f
  have key : depInProof_55 ρ f (x ()) ∈ submoduleDep_9 p dep (intermediateFieldAlgebraicClosure p) 1 ((1 - e) * P.N) := by
    refine gMemSubmoduleDep (hd.aevalIffSumAlgEquiv z) ?_
    rw [← hd.ker _ hNLeP, LinearMap.mem_ker]
    ext ⟨F, hF⟩
    have hF' : F ∈ submoduleSubmodule_4 p dep P.N ((1 - e) * P.N) (K.map (negLeNegTransLt e)) ⊔
      (submoduleDep_4 dep (intermediateFieldAlgebraicClosure p) (wittVector_2 p (intermediateFieldAlgebraicClosure p) z) (valuationLtOne_2 Finset.univ) (2 * e * P.N) ⊓
        submoduleDep_6 p dep (intermediateFieldAlgebraicClosure p) 1 ((1 - e) * P.N)) := hLamEqZero hF
    obtain ⟨F₁, hF₁, F₂, hF₂, rfl⟩ := Submodule.mem_sup.1 hF'
    have h₁ := submoduleSubmoduleLeSubmoduleDep _ _ _ hF₁
    rw [show (⟨F₁ + F₂, hF⟩ : submoduleDep_5 p dep (intermediateFieldAlgebraicClosure p) ((1 - e) * P.N)) = ⟨F₁, h₁⟩ + ⟨F₂, hF₂.2⟩ from rfl,
      map_add, LinearMap.zero_apply]
    have hg : depInProof_55 ρ f (x ()) ∈ submoduleDep_10 p dep (intermediateFieldAlgebraicClosure p) (valuationLtOne_2 Finset.univ) (2 * e * P.N) :=
      depMemRestrictSupport ρ f (hU hx) fun a t ht hat => by
        change finsuppWeight p (valuationLtOne_2 Finset.univ) a ≤ 2 * e * P.N
        have h1 : valuationLtOne_2 (Finset.univ : Finset ι) = 1 := funext fun l => by simp [valuationLtOne_2]
        rw [hat, h1]
        exact ht
    rw [mulEqZero_77 hd hNLeP z Finset.univ _ hg hF₂.2 hF₂.1, add_zero,
      ← depIdentity_96 hd ρ f hHDvdAlgebraMap hNLeP]
    exact submoduleDepEqZero hd ρ f hHDvdAlgebraMap hNLeP hO hCutEqMin hT K hK _
      (hUK (Submodule.mem_map_of_mem hx)) F₁ h₁ hF₁
  by_contra hNeInProof
  exact not_le.2 hc (((mem_restrictSupport_iff (intermediateFieldAlgebraicClosure p)).1 key)
    (mem_support_iff.2 (by rwa [depIdentity_86])))

end Arithmetic.AbcPolynomialMethod
