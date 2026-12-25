module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelAxioms.FpSpace

@[expose] public section

open Filter Module Submodule
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.Top
variable {p : ℕ} [Fact p.Prime]

abbrev submoduleAddSubmonoid (p : ℕ) [Fact p.Prime] := Submodule (ZMod p) (FpSpace p)
abbrev aevalNeIdeal (d : FpSpace p) : submoduleAddSubmonoid p := span (ZMod p) {d}
abbrev coordImpl (p : ℕ) [Fact p.Prime] (s : Finset ℕ) : submoduleAddSubmonoid p := Finsupp.supported (ZMod p) (ZMod p) (s : Set ℕ)
abbrev A (p : ℕ) [Fact p.Prime] (n : ℕ) : submoduleAddSubmonoid p := coordImpl p (Finset.range n)

theorem coordIff_6 {s : Finset ℕ} {v : FpSpace p} : v ∈ coordImpl p s ↔ ∀ i ∉ s, v i = 0 := by
  simp [Finsupp.mem_supported']
theorem iffCoordIffFiniteDimensional {n : ℕ} {v : FpSpace p} : v ∈ A p n ↔ ∀ i ≥ n, v i = 0 := by simp [coordIff_6]
theorem finiteDimensionalZModEq (i : ℕ) (v : FpSpace p) : coordFunctional p i v = v i := rfl
instance (s : Finset ℕ) : FiniteDimensional (ZMod p) (coordImpl p s) := by
  rw [coordImpl, Finsupp.supported_eq_span_single]
  exact FiniteDimensional.span_of_finite _ (s.finite_toSet.image _)
theorem coordEqBot : coordImpl p ∅ = ⊥ := by simp [coordImpl]
theorem coordIdentity_6 (i : ℕ) (s : Finset ℕ) : coordImpl p (insert i s) = aevalNeIdeal (e p i) ⊔ coordImpl p s := by
  rw [coordImpl, coordImpl, Finsupp.supported_eq_span_single, Finsupp.supported_eq_span_single, Finset.coe_insert,
    Set.image_insert_eq, span_insert]
  rfl
theorem coordIff_2 {i : ℕ} {s : Finset ℕ} : e p i ∈ coordImpl p s ↔ i ∈ s := by
  refine ⟨fun h => by_contra fun hi => ?_, fun h => coordIff_6.2 fun j hj => ?_⟩
  · simpa [e] using coordIff_6.1 h i hi
  · exact Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem h hj).symm
theorem coordIdentity_7 (s : Finset ℕ) (i : ℕ) : coordImpl p s ⊓ LinearMap.ker (coordFunctional p i) = coordImpl p (s.erase i) := by
  ext v
  simp only [mem_inf, coordIff_6, LinearMap.mem_ker, finiteDimensionalZModEq, Finset.mem_erase]
  grind

theorem vMembership_12 (v : FpSpace p) : ∀ᶠ n in atTop, v ∈ A p n := by
  filter_upwards [eventually_gt_atTop (v.support.sup id)] with n hn
  refine iffCoordIffFiniteDimensional.2 fun i hi => by_contra fun h => ?_
  exact (Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 h)).not_gt (hn.trans_le hi)
theorem bBound_21 (B : submoduleAddSubmonoid p) [FiniteDimensional (ZMod p) B] : ∀ᶠ n in atTop, B ≤ A p n := by
  obtain ⟨s, rfl⟩ := (Submodule.fg_iff_finiteDimensional B).2 inferInstance
  filter_upwards [(eventually_all_finset s).2 fun v _ => vMembership_12 v] with n hn using span_le.2 hn

theorem finrankIdentity_9 {B : submoduleAddSubmonoid p} [FiniteDimensional (ZMod p) B] {d : FpSpace p} (hd : d ∉ B) :
    (finrank (ZMod p) ↥(aevalNeIdeal d ⊔ B) : ℝ) = finrank (ZMod p) B + 1 := by
  have sum := finrank_sup_add_finrank_inf_eq (aevalNeIdeal d) B
  rw [(disjoint_span_singleton_of_notMem hd).symm.eq_bot, finrank_bot,
    finrank_span_singleton fun h : d = 0 => hd (h ▸ B.zero_mem)] at sum
  exact_mod_cast sum.trans (add_comm _ _)
theorem linearMapEqB {B : submoduleAddSubmonoid p} {d : FpSpace p} {φ : FpDual p} (hd : d ∈ B) (h : φ d ≠ 0) :
    aevalNeIdeal d ⊔ B ⊓ LinearMap.ker φ = B := by
  refine le_antisymm (sup_le ((span_singleton_le_iff_mem _ _).2 hd) inf_le_left) fun v hvImpl => ?_
  refine mem_sup.2 ⟨(φ v / φ d) • d, smul_mem _ _ (mem_span_singleton_self d), v - (φ v / φ d) • d,
    ⟨sub_mem hvImpl (smul_mem _ _ hd), ?_⟩, add_sub_cancel _ _⟩
  simp [h]
theorem finrankIdentity_14 {B : submoduleAddSubmonoid p} [FiniteDimensional (ZMod p) B] {d : FpSpace p} {φ : FpDual p} (hd : d ∈ B) (h : φ d ≠ 0) :
    (finrank (ZMod p) B : ℝ) = finrank (ZMod p) ↥(B ⊓ LinearMap.ker φ) + 1 := by
  rw [← finrankIdentity_9 (d := d) fun h' => h (mem_inf.1 h').2, linearMapEqB hd h]
theorem uNotMem {C : submoduleAddSubmonoid p} {u v : FpSpace p} (hu : u ∉ C) (hvImpl : v ∉ aevalNeIdeal u ⊔ C) : u ∉ aevalNeIdeal v ⊔ C := by
  intro h
  obtain ⟨_, hw, c, hc, e⟩ := mem_sup.1 h
  obtain ⟨r, rfl⟩ := mem_span_singleton.1 hw
  obtain rfl | hr := eq_or_ne r 0
  · exact hu (by simpa [← e] using hc)
  · refine hvImpl (((aevalNeIdeal u ⊔ C).smul_mem_iff hr).1 ?_)
    rw [eq_sub_of_add_eq e]
    exact sub_mem (mem_sup_left (mem_span_singleton_self u)) (mem_sup_right hc)
theorem submoduleFgIffFiniteDimensional {P : submoduleAddSubmonoid p → Prop} {C B : submoduleAddSubmonoid p} [FiniteDimensional (ZMod p) B] (le : C ≤ B) (base : P C)
    (step : ∀ D d, D ≤ B → d ∈ B → d ∉ D → P D → P (aevalNeIdeal d ⊔ D)) : P B := by
  classical
  obtain ⟨s, hs⟩ := (Submodule.fg_iff_finiteDimensional B).2 inferInstance
  have all : ∀ t : Finset (FpSpace p), (t : Set (FpSpace p)) ⊆ B → P (span (ZMod p) t ⊔ C) := fun t => by
    induction t using Finset.induction_on with
    | empty => simpa using base
    | insert d t _ ih =>
      intro sub
      rw [Finset.coe_insert, Set.insert_subset_iff] at sub
      rw [Finset.coe_insert, span_insert, sup_assoc]
      by_cases hd : d ∈ span (ZMod p) (t : Set (FpSpace p)) ⊔ C
      · rw [sup_eq_right.2 ((span_singleton_le_iff_mem _ _).2 hd)]
        exact ih sub.2
      · exact step _ d (sup_le (span_le.2 sub.2) le) sub.1 hd (ih sub.2)
  simpa only [hs, sup_eq_left.2 le] using all s (hs ▸ subset_span)

theorem isHomogeneousIffClosure {B : submoduleAddSubmonoid p} [FiniteDimensional (ZMod p) B] {d : FpSpace p} (hd : d ∉ B) :
    ∃ φ : FpDual p, IsNonzeroFinitelySupported p φ ∧ φ d = 1 ∧ ∀ v ∈ B, φ v = 0 := by
  obtain ⟨ψ, h₁, h₂⟩ := exists_dual_map_eq_bot_of_notMem hd inferInstance
  obtain ⟨n, hB, hn⟩ := ((bBound_21 B).and (vMembership_12 d)).exists
  let φ : FpDual p := (ψ d)⁻¹ • ψ ∘ₗ (A p n).subtype ∘ₗ Finsupp.restrictDom _ _ (Finset.range n : Set ℕ)
  have on : ∀ v ∈ A p n, φ v = (ψ d)⁻¹ * ψ v := fun v hvImpl => by
    have : Finsupp.restrictDom (ZMod p) (ZMod p) (Finset.range n : Set ℕ) v = ⟨v, hvImpl⟩ :=
      LinearMap.congr_fun (Finsupp.restrictDom_comp_subtype (R := ZMod p) (Finset.range n : Set ℕ)) ⟨v, hvImpl⟩
    simp [φ, this]
  have one : φ d = 1 := by rw [on d hn, inv_mul_cancel₀ h₁]
  refine ⟨φ, ⟨fun h => by simp [h] at one, ?_⟩, one, fun v hvImpl => ?_⟩
  · filter_upwards [eventually_ge_atTop n] with m hm
    simp [φ, e, Finsupp.restrictDom_apply, Finsupp.filter_single_of_neg, hm]
  · rw [on v (hB hvImpl), show ψ v = 0 from (mem_bot _).1 (h₂ ▸ mem_map_of_mem hvImpl), mul_zero]
theorem atTopIdentity {B : submoduleAddSubmonoid p} [FiniteDimensional (ZMod p) B] {d : FpSpace p} (hd : d ∉ B) : ∃ g : eventuallyFixingGL p,
    g.1 (e p 0) = d ∧ ∀ᶠ n in atTop, ∀ v ∈ B.map (g⁻¹).1.toLinearMap, (subgroupZMod_5 p 0 n).1 v = v := by
  obtain ⟨φ, hφ, h₁, h₂⟩ := isHomogeneousIffClosure hd
  obtain ⟨g, hg⟩ := eventuallyFixingGL.derivationIdentity ![d] ![φ] (by simpa using hφ) (by simpa using h₁)
  refine ⟨g, (hg 0).1, ?_⟩
  filter_upwards [bBound_21 (B.map (g⁻¹).1.toLinearMap)] with n hn v hvImpl
  have signIdentity : v n = 0 := iffCoordIffFiniteDimensional.1 (hn hvImpl) n le_rfl
  have isOpenMemTarget : v 0 = 0 := by
    obtain ⟨w, hw, rfl⟩ := hvImpl
    exact (LinearMap.congr_fun (hg 0).2 w).trans (h₂ w hw)
  ext i
  change v ((Equiv.swap 0 n).symm i) = v i
  rw [Equiv.symm_swap, Equiv.swap_apply_def]
  split_ifs <;> simp_all
theorem algebraMapEqMatrixDependent {u v : FpSpace p} (hvImpl : v ≠ 0) (hu : u ∉ aevalNeIdeal v) :
    ∃ g : eventuallyFixingGL p, g.1 (e p 0) = u ∧ g.1 (e p 1) = v := by
  have ind : LinearIndependent (ZMod p) ![u, v] :=
    LinearIndependent.pair_symm_iff.1 ((LinearIndependent.pair_iff' hvImpl).2 fun r h => hu (mem_span_singleton.2 ⟨r, h⟩))
  obtain ⟨φ, hφ, h⟩ := ringHomEqLamSubmodule _ ind
  obtain ⟨g, hg⟩ := eventuallyFixingGL.derivationIdentity _ φ hφ h
  exact ⟨g, (hg 0).1, (hg 1).1⟩

def adjoinLeSubmodule (B : submoduleAddSubmonoid p) : Subgroup (eventuallyFixingGL p) where
  carrier := {g | ∀ v, g.1 v ∈ B ↔ v ∈ B}
  mul_mem' hg hh v := (hg _).trans (hh v)
  one_mem' _ := Iff.rfl
  inv_mem' {g} hg v := by simpa using (hg ((g⁻¹).1 v)).symm
theorem gMembership_12 (g : eventuallyFixingGL p) : ∀ᶠ n in atTop, g ∈ adjoinLeSubmodule (A p n) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventuallyFixingGL.finsuppLapplyIdentity_4 g)
  filter_upwards [eventually_ge_atTop N] with n hn v
  refine iffCoordIffFiniteDimensional.trans (.trans (forall₂_congr fun i hi => ?_) iffCoordIffFiniteDimensional.symm)
  have := LinearMap.congr_fun (hN i (hn.trans hi)) (g.1 v)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, finiteDimensionalZModEq] at this
  rw [this]
theorem linearMapIdentity_2 {B : submoduleAddSubmonoid p} {g : eventuallyFixingGL p} (hg : g ∈ adjoinLeSubmodule B) (φ : FpDual p) :
    (B ⊓ LinearMap.ker φ).map g.1.toLinearMap = B ⊓ LinearMap.ker (toLinearMapOnePoint g φ) := by
  ext v
  obtain ⟨v, rfl⟩ := g.1.surjective v
  simp [hg v]
theorem toLinearMapEqB {B : submoduleAddSubmonoid p} {g : eventuallyFixingGL p} (hg : g ∈ adjoinLeSubmodule B) : B.map g.1.toLinearMap = B := by
  simpa using linearMapIdentity_2 hg 0

end ArithmeticProofFramework.ResidueGeometry.Top
