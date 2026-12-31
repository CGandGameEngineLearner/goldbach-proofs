import Conjectures.LanglandsBridges.Assembly.Weil
open Filter Polynomial IntermediateField
noncomputable section
namespace DanusWeil
namespace Places
variable (k F : Type) [Field k] [Fintype k] [Field F] [Algebra k F]
variable {P : Type} {Γ : P → Type} [∀ i, LinearOrderedCommGroupWithZero (Γ i)]
variable (v : ∀ i : P, Valuation (AlgebraicClosure F) (Γ i))
def act (w : W k F) : Gal(AlgebraicClosure F/F) := w.val.1
def inertia (i : P) : Subgroup (W k F) where
  carrier := {w | deg k F w = 1 ∧ (∀ x, v i ((act k F w) x) = v i x) ∧
    ∀ x, v i x ≤ 1 → v i ((act k F w) x - x) < 1}
  one_mem' := by
    refine ⟨map_one _, fun x => rfl, fun x _ => ?_⟩
    change v i (x - x) < 1
    simp
  mul_mem' := by
    rintro a b ⟨ha,fa,ga⟩ ⟨hb,fb,gb⟩
    refine ⟨by rw [map_mul,ha,hb,one_mul], fun x => (fa _).trans (fb x), fun x h => ?_⟩
    change v i ((act k F a) ((act k F b) x) - x) < 1
    rw [← sub_add_sub_cancel _ ((act k F b) x) x]
    exact (v i).map_add_lt (ga _ ((fb x).trans_le h)) (gb x h)
  inv_mem' := by
    rintro a ⟨ha,fa,ga⟩
    have h (x) : v i ((act k F a).symm x) = v i x := by
      simpa using (fa ((act k F a).symm x)).symm
    refine ⟨by rw [map_inv,ha,inv_one], h, fun x hx => ?_⟩
    change v i ((act k F a).symm x - x) < 1
    rw [Valuation.map_sub_swap]
    simpa using ga _ ((h x).trans_le hx)
variable (hv : ∀ a : F, ∀ᶠ i in cofinite, v i (algebraMap F _ a) ≤ 1)
include hv
theorem eventually_bounded (x : AlgebraicClosure F) :
    ∀ᶠ i in cofinite, v i x ≤ 1 := by
  let p := minpoly F x
  have hp : p.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral x)
  have hh : ∀ᶠ i in cofinite, ∀ n ∈ (↑p.support : Set ℕ),
      v i (algebraMap F _ (p.coeff n)) ≤ 1 :=
    (eventually_all_finite p.support.finite_toSet).mpr fun n _ => hv _
  filter_upwards [hh] with i hi
  let R := (v i).valuationSubring
  have hl : p.map (algebraMap F _) ∈ lifts (algebraMap R (AlgebraicClosure F)) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    rw [coeff_map]
    refine ⟨⟨algebraMap F (AlgebraicClosure F) (p.coeff n),?_⟩,rfl⟩
    change v i (algebraMap F _ (p.coeff n)) ≤ 1
    by_cases hn : n ∈ p.support
    · exact hi n hn
    · rw [notMem_support_iff.mp hn,map_zero,map_zero]
      exact zero_le_one
  obtain ⟨q,hq,_,hm⟩ := lifts_and_degree_eq_and_monic hl (hp.map _)
  have hint : IsIntegral R x := by
    refine ⟨q,hm,?_⟩
    change aeval x q = 0
    rw [← aeval_map_algebraMap (AlgebraicClosure F),hq,aeval_map_algebraMap]
    exact minpoly.aeval F x
  obtain ⟨y,hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hint
  rw [← hy]
  exact y.property
theorem inertia_fixes (x : AlgebraicClosure F) :
    ∀ᶠ i in cofinite, ∀ w ∈ inertia k F v i, act k F w x = x := by
  classical
  let S := ((minpoly F x).aroots (AlgebraicClosure F)).toFinset
  have hh : ∀ᶠ i in cofinite, ∀ y ∈ (↑S : Set (AlgebraicClosure F)),
      v i (y-x)⁻¹ ≤ 1 :=
    (eventually_all_finite S.finite_toSet).mpr fun y _ => eventually_bounded F v hv _
  filter_upwards [hh,eventually_bounded F v hv x] with i hi hx w hw
  have hs : act k F w x ∈ S := by
    apply Multiset.mem_toFinset.mpr
    exact mem_aroots.mpr ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral x),
      minpoly.aeval_algHom F (act k F w).toAlgHom x⟩
  by_contra h
  have hn := hi _ hs
  rw [Valuation.map_inv,inv_le_one₀ ((v i).pos_iff.mpr (sub_ne_zero.mpr h))] at hn
  exact (hw.2.2 x hx).not_ge hn

theorem inertia_cofinite (O : Set (W k F)) (ho : IsOpen O) (h1 : 1 ∈ O) :
    {i | ¬ (inertia k F v i : Set (W k F)) ⊆ O}.Finite := by
  obtain ⟨U,hu,rfl⟩ := isOpen_induced_iff.mp ho
  let j : G F → G F × Multiplicative ℤ := fun x => (x,1)
  have hj : Continuous j := by unfold j; fun_prop
  have hx : j ⁻¹' U ∈ nhds (1 : G F) := (hu.preimage hj).mem_nhds h1
  obtain ⟨_, ⟨_, ⟨E,hE : FiniteDimensional F E,rfl⟩,rfl⟩,hsub⟩ :=
    (galGroupBasis F (AlgebraicClosure F)).nhds_one_hasBasis.mem_iff.mp hx
  have hfg : Algebra.EssFiniteType F E := inferInstance
  obtain ⟨s,rfl⟩ := essFiniteType_iff.mp hfg
  have hh : ∀ᶠ i in cofinite, ∀ x ∈ (↑s : Set (AlgebraicClosure F)),
      ∀ w ∈ inertia k F v i, act k F w x = x :=
    (eventually_all_finite s.finite_toSet).mpr fun x _ => inertia_fixes k F v hv x
  change ∀ᶠ i in cofinite, (inertia k F v i : Set (W k F)) ⊆ _
  filter_upwards [hh] with i hi w hw
  have hfix : w.val.1 ∈ (adjoin F (↑s : Set (AlgebraicClosure F))).fixingSubgroup := by
    let a := (adjoin F (↑s : Set (AlgebraicClosure F))).val
    have eq : (act k F w).toAlgHom.comp a = a := by
      apply adjoin_algHom_ext
      intro x h
      exact hi x h w hw
    exact fun x => DFunLike.congr_fun eq x
  have h2 : w.val.2 = 1 := hw.1
  change (w.val.1,w.val.2) ∈ U
  rw [h2]
  exact hsub hfix
#print axioms inertia_cofinite
end Places
end DanusWeil
