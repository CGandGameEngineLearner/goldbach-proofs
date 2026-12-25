module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCoordinatePolynomials.ElimInrDep

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.DepWittVectorTheory
open MvPolynomial WittVectorDegrees

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

def finitePlaceEqFinrank (u : elimInr dep) : Set (elimInr dep) := {t | t.1.1 = u.1.1 ∧ t.1.2 < u.1.2}

variable (p K) in
def depInProof_6 (u : elimInr dep) : idealMvPowerSeries (idealMvPowerSeries K dep) dep := isRelPrimeBind p dep K (X u) - C (X u) - X u

theorem mvPolynomialMemSupported_2 {σ R : Type*} [CommRing R] {T : Set σ} {t : σ} (ht : t ∈ T) :
    (X t : MvPolynomial σ R) ∈ supported R T :=
  Algebra.subset_adjoin ⟨t, ht, rfl⟩

theorem depMemA (u : elimInr dep) (A : Subring (idealMvPowerSeries (idealMvPowerSeries K dep) dep))
    (hw : ∀ t ∈ finitePlaceEqFinrank u, C (X t) ∈ A) (he : ∀ t ∈ finitePlaceEqFinrank u, X t ∈ A) : depInProof_6 p K u ∈ A := by
  have h := coeffMemA (a := WittVector.map (C : idealMvPowerSeries K dep →+* idealMvPowerSeries (idealMvPowerSeries K dep) dep) (aevalIdentity p dep K u.1.1))
    (b := aevalIdentity p dep (idealMvPowerSeries K dep) u.1.1) A u.1.2 (fun i hi => ?_) (fun i hi => ?_)
  · rwa [WittVector.map_coeff, aevalIdentityEqZero, aevalIdentityEqZero, ← depEqWittVector] at h
  · rw [WittVector.map_coeff, aevalIdentityIdentity (hi.trans u.2)]
    exact hw _ ⟨rfl, hi⟩
  · rw [aevalIdentityIdentity (hi.trans u.2)]
    exact he _ ⟨rfl, hi⟩

theorem depEqZero_7 {u v : elimInr dep} (hvImpl : v ∉ finitePlaceEqFinrank u) :
    (depInProof_6 p K u).coeff (Finsupp.single v 1) = 0 := by
  have h : depInProof_6 p K u ∈ supported (idealMvPowerSeries K dep) (finitePlaceEqFinrank u) :=
    depMemA u (supported (idealMvPowerSeries K dep) (finitePlaceEqFinrank u)).toSubring
      (fun t _ => Subalgebra.algebraMap_mem _ _) fun t ht => mvPolynomialMemSupported_2 ht
  by_contra h0
  exact hvImpl (mem_supported.1 h ((mem_vars_iff_mem_support v).2 ⟨_, mem_support_iff.2 h0, by simp⟩))

theorem depMemSupported (u : elimInr dep) (I : ProjectiveVarietiesCondition dep) : (depInProof_6 p K u).coeff I ∈ supported K (finitePlaceEqFinrank u) := by
  obtain ⟨G, hG⟩ := depMemA (p := p) u
    (MvPolynomial.map (σ := elimInr dep) (supported K (finitePlaceEqFinrank u)).toSubring.subtype).range
    (fun t ht => ⟨C ⟨X t, mvPolynomialMemSupported_2 ht⟩, map_C _ _⟩) fun t _ => ⟨X t, map_X _ _⟩
  rw [← hG, coeff_map]
  exact (G.coeff I).2

theorem depIdentity_41 [DecidableEq ι] (u v : elimInr dep) :
    (isRelPrimeBind p dep K (X u)).coeff (Finsupp.single v 1) =
      (if u = v then 1 else 0) + (depInProof_6 p K u).coeff (Finsupp.single v 1) := by
  have h0 : (0 : ProjectiveVarietiesCondition dep) ≠ Finsupp.single v 1 := (Finsupp.single_ne_zero.2 one_ne_zero).symm
  rw [depInProof_6, MvPolynomial.coeff_sub, MvPolynomial.coeff_sub, coeff_C, ite_eq_right h0, coeff_X]
  simp only [Finsupp.single_left_inj one_ne_zero]
  ring

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.DepWittVectorTheory
