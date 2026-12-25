module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCoordinatePolynomials.ElimInrDep

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.DepWittVectorTheory
open MvPolynomial WittVectorDegrees

variable {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] [DecidableEq ι]

theorem addIdentity_15 (a b : ProjectiveVarietiesCondition dep) : mapDomainEqDegree p (a + b) = mapDomainEqDegree p a + mapDomainEqDegree p b :=
  funext fun _ => map_add _ a b

theorem depEqZero : mapDomainEqDegree p (0 : ProjectiveVarietiesCondition dep) = 0 :=
  funext fun _ => map_zero _

theorem finsuppEqSingle (v : elimInr dep) (l : ι) :
    mapDomainEqDegree p (Finsupp.single v 1) l = if v.1.1 = l then p ^ v.1.2 else 0 :=
  WeightedHomogeneousComponentEqZeroTheory.finsuppIdentity_10 _ v

variable (p dep K) in
def depInProof_18 (l : ι) : MulCompatibleAddSubgroups (idealMvPowerSeries (idealMvPowerSeries K dep) dep) where
  F x :=
    { carrier := {G | ∀ I, ∀ a ∈ (G.coeff I).support, ((mapDomainEqDegree p a l + mapDomainEqDegree p I l : ℕ) : ℤ) = x}
      zero_mem' := fun I a ha => by simp at ha
      add_mem' := fun {G H} hG hH I a ha => by
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at ha
        rcases Finset.mem_union.mp (support_add ha) with h | h
        exacts [hG I a h, hH I a h]
      neg_mem' := fun {G} hG I a ha => hG I a (by simpa using ha) }
  one := by
    intro I a ha
    rw [coeff_one] at ha
    split_ifs at ha with h
    · subst h
      rw [← C_1] at ha
      rw [WeightedHomogeneousComponentEqZeroTheory.aEqZero_4 ha, depEqZero]
      simp
    · simp at ha
  mul := by
    intro x y G H hG hH I a ha
    rw [coeff_mul] at ha
    obtain ⟨⟨I₁, I₂⟩, hI, ha'⟩ := Finset.mem_biUnion.mp (support_sum ha)
    obtain ⟨a₁, h₁, a₂, h₂, rfl⟩ := Finset.mem_add.mp (support_mul _ _ ha')
    have hI' : I₁ + I₂ = I := by simpa using hI
    rw [← hG I₁ a₁ h₁, ← hH I₂ a₂ h₂, ← hI', addIdentity_15, addIdentity_15]
    simp only [Pi.add_apply]
    push_cast
    ring

theorem monomialMemDep_6 (l : ι) (I a : ProjectiveVarietiesCondition dep) (c : K) :
    (monomial I (monomial a c) : idealMvPowerSeries (idealMvPowerSeries K dep) dep) ∈ (depInProof_18 p dep K l).F (mapDomainEqDegree p a l + mapDomainEqDegree p I l : ℕ) := by
  intro I' a' ha
  rw [coeff_monomial] at ha
  split_ifs at ha with h
  · subst h
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  · simp at ha

variable [Fact p.Prime]

theorem depMembership_31 (l : ι) (v : elimInr dep) :
    isRelPrimeBind p dep K (X v) ∈ (depInProof_18 p dep K l).F ((if v.1.1 = l then p ^ v.1.2 else 0 : ℕ) : ℤ) := by
  have hdegImpl : ∀ t : elimInr dep, ((mapDomainEqDegree p (Finsupp.single t 1) l : ℕ) : ℤ) =
      (if t.1.1 = l then 1 else 0) * (p : ℤ) ^ t.1.2 := by
    intro t
    rw [finsuppEqSingle]
    split_ifs <;> simp
  have hw : AnalyticAtCondition (depInProof_18 p dep K l) (if v.1.1 = l then 1 else 0) v.1.2
      (WittVector.map (C : idealMvPowerSeries K dep →+* idealMvPowerSeries (idealMvPowerSeries K dep) dep) (aevalIdentity p dep K v.1.1)) := by
    intro i hi
    have hi' : i < dep v.1.1 := lt_of_le_of_lt hi v.2
    have h := monomialMemDep_6 (p := p) l 0 (Finsupp.single (elimInrDep_4 _ i hi') 1) (1 : K)
    rw [depEqZero, Pi.zero_apply, add_zero, hdegImpl] at h
    rw [WittVector.map_coeff, aevalIdentityIdentity hi']
    exact h
  have he : AnalyticAtCondition (depInProof_18 p dep K l) (if v.1.1 = l then 1 else 0) v.1.2 (aevalIdentity p dep (idealMvPowerSeries K dep) v.1.1) := by
    intro i hi
    have hi' : i < dep v.1.1 := lt_of_le_of_lt hi v.2
    have h := monomialMemDep_6 (p := p) l (Finsupp.single (elimInrDep_4 _ i hi') 1) 0 (1 : K)
    rw [depEqZero, Pi.zero_apply, zero_add, hdegImpl] at h
    rw [aevalIdentityIdentity hi']
    exact h
  have h := (hw.add he) v.1.2 le_rfl
  rw [depEqWittVector]
  convert h using 2
  split_ifs <;> simp

theorem depMembership_29 (l : ι) (b : ProjectiveVarietiesCondition dep) (c : K) :
    isRelPrimeBind p dep K (monomial b c) ∈ (depInProof_18 p dep K l).F (mapDomainEqDegree p b l) := by
  have hC : ∀ c : K, algebraMap K (idealMvPowerSeries (idealMvPowerSeries K dep) dep) c ∈ (depInProof_18 p dep K l).F 0 := fun c => by
    have h := monomialMemDep_6 (p := p) l (0 : ProjectiveVarietiesCondition dep) 0 c
    rw [depEqZero] at h
    exact h
  rw [aeval_unique (isRelPrimeBind p dep K)]
  refine MulCompatibleAddSubgroups.mvPolynomialEqAlgebraMap_2 _ hC (fun v => ((if v.1.1 = l then p ^ v.1.2 else 0 : ℕ) : ℤ)) _ _ _
    (fun v _ => depMembership_31 l v) fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  exact finsuppIdentity_2 b

theorem addIdentity_186 {I a : ProjectiveVarietiesCondition dep} {Q : idealMvPowerSeries K dep} (ha : a ∈ ((isRelPrimeBind p dep K Q).coeff I).support) :
    ∃ b ∈ Q.support, mapDomainEqDegree p b = mapDomainEqDegree p a + mapDomainEqDegree p I := by
  rw [Q.as_sum, map_sum, coeff_sum] at ha
  obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.mp (support_sum ha)
  refine ⟨b, hb, funext fun l => ?_⟩
  exact_mod_cast (depMembership_29 l b _ I a hab).symm

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.DepWittVectorTheory
