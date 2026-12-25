module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.FiltrationSystems.SubmoduleZMod

@[expose] public section
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.InsertEraseMinSelfTheory
open ResidueGeometry
variable {p m : ℕ} {ι : ℕ ↪ ℕ} {g : stableGLModPow p m} {d : ℕ} {a : VectorModPow p m}

theorem valueEqZero_244 : a ∈ low p m d ↔ ∀ l, d ≤ l → a l = 0 := by
  simp only [low, Finsupp.mem_supported', Set.mem_Iio, not_lt]

theorem aEqSum_3 (h : a ∈ low p m d) : a = ∑ l : Fin d, a l • basisVec l := by
  ext k
  rw [Finsupp.finsetSum_apply]
  by_cases hk : k < d
  · rw [Finset.sum_eq_single ⟨k, hk⟩ (fun l _ e => by simp [Fin.val_ne_of_ne e]) (by simp)]
    simp
  · rw [valueEqZero_244.1 h k (not_lt.1 hk)]
    exact (Finset.sum_eq_zero fun l _ => by simp [(l.2.trans_le (not_lt.1 hk)).ne]).symm

theorem finrankIdentityIdentity_11 (h : g.1.symm a ∈ low p m d) :
    isHomogeneousIdentity ι a = fun ω => ∑ l : Fin d, g.1.symm a l * isHomogeneousIdentity ι (ResidueGeometry.column g l) ω := by
  have sum : ∀ (s : Finset (Fin d)) (b : Fin d → VectorModPow p m), isHomogeneousIdentity ι (∑ l ∈ s, b l) = fun ω => ∑ l ∈ s, isHomogeneousIdentity ι (b l) ω := by
    intro s b
    induction s using Finset.induction_on with
    | empty => exact funext fun ω => by simp [linearForm]
    | insert l s hl ih => simp only [Finset.sum_insert hl, formEqSym, ih]
  have coords : a = ∑ l : Fin d, g.1.symm a l • ResidueGeometry.column g l := by
    conv_lhs => rw [← g.1.apply_symm_apply a, aEqSum_3 h]
    simp only [map_sum, map_smul]
  conv_lhs => rw [coords, sum]
  simp only [mulEqMvPolynomial]

theorem lowMembership_2 (hg : stableGL.ActsBelow g d) (h : a ∈ low p m d) : g.1 a ∈ low p m d := by
  rw [aEqSum_3 h, map_sum]
  refine Submodule.sum_mem _ fun l _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ fun k hk => Finset.mem_range.1 (hg.2 l l.2 hk)

variable [Fact p.Prime]

theorem lowEqAdd (hg : stableGL.ActsBelow g d) (hg' : stableGL.ActsBelow g⁻¹ d) : low p m d = wittVector_3 g fun _ : Fin d => m + 1 := by
  ext a
  rw [valueEqZero_195 fun _ => le_rfl, ← valueEqZero_244]
  simp only [Nat.sub_self, pow_zero, one_dvd, implies_true, true_and]
  exact ⟨lowMembership_2 hg', fun h => g.1.apply_symm_apply a ▸ lowMembership_2 hg h⟩

theorem submoduleSizeGtFinrankIdentity (hg : stableGL.ActsBelow g d) (hg' : stableGL.ActsBelow g⁻¹ d) :
    IsDeterminedBy (submoduleSize (coordIndices (p ^ (m + 1)) ι d)) (fun ω (l : Fin d) => isHomogeneousIdentity ι (ResidueGeometry.column g l) ω) ∧
    IsDeterminedBy (fun ω (l : Fin d) => isHomogeneousIdentity ι (ResidueGeometry.column g l) ω) (submoduleSize (coordIndices (p ^ (m + 1)) ι d)) := by
  have two : 2 ≤ p ^ (m + 1) := (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow m.succ_ne_zero p)
  have one : ∀ l : Fin d, (basisVec l : VectorModPow p m) ∈ low p m d := fun l =>
    valueEqZero_244.2 fun k hk => by simp [(l.2.trans_le hk).ne]
  refine ⟨fun ω ω' e => ?_, fun ω ω' e => funext fun l => ?_⟩
  · refine (Setoid.ext_iff.1 (rangeImageGtCoord ι two d) ω ω').1 (funext fun l => ?_)
    beta_reduce
    rw [← finsuppEqCoord, show linearForm _ ι (Finsupp.single (l : ℕ) 1) = _ from finrankIdentityIdentity_11 (lowMembership_2 hg' (one l))]
    exact Finset.sum_congr rfl fun k _ => congrArg _ (congrFun e k)
  · exact dependsOnRangeImage ι (hg.2 l l.2) fun n hn => congrFun e ⟨n, hn⟩

theorem addEqWittVector_2 {N : subringInProof_5 p m} (h : N.FG) :
    ∃ (g : stableGLModPow p m) (d : ℕ) (j : Fin d → ℕ), (∀ l, j l ≤ m + 1) ∧ N = wittVector_3 g j :=
  let ⟨d, hd⟩ := lowIff.1 h
  let ⟨g, j, _, _, hj, e⟩ := tendstoBound_2 hd
  ⟨g, d, j, hj, e⟩

end ArithmeticProofFramework.PrimePowerModules.InsertEraseMinSelfTheory
