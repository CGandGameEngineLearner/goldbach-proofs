module

public import Mathlib

@[expose] public section

open Filter Finsupp
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.SymmCompCompSymmTheory

section Reduction
variable {R K : Type} [CommRing R] [CommRing K] (φ : R →+* K)

def grpOver (a : ℕ →₀ R) : ℕ →₀ K := a.mapRange φ φ.map_zero
def endInProof_16 (f : Module.End R (ℕ →₀ R)) : Module.End K (ℕ →₀ K) :=
  linearCombination K fun l => grpOver φ (f (single l 1))

theorem grpOverIdentity_27 (a b : ℕ →₀ R) : grpOver φ (a + b) = grpOver φ a + grpOver φ b := by ext; simp [grpOver]
theorem grpOverEqStar (c : R) (a : ℕ →₀ R) : grpOver φ (c • a) = φ c • grpOver φ a := by ext; simp [grpOver]
theorem grpOverEqSingle (l : ℕ) (c : R) : grpOver φ (single l c) = single l (φ c) := mapRange_single
theorem singleEqGrpOver (f : Module.End R (ℕ →₀ R)) (l : ℕ) : endInProof_16 φ f (single l 1) = grpOver φ (f (single l 1)) := by
  simp [endInProof_16]
theorem grpOverIdentity_15 (f : Module.End R (ℕ →₀ R)) (a : ℕ →₀ R) : endInProof_16 φ f (grpOver φ a) = grpOver φ (f a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [grpOver]
  | add a b ha hb => rw [grpOverIdentity_27, map_add, ha, hb, map_add, grpOverIdentity_27]
  | single l c =>
    rw [grpOverEqSingle, ← smul_single_one, map_smul, singleEqGrpOver, ← smul_single_one l c, map_smul, grpOverEqStar]
theorem oneIdentity_99 : endInProof_16 φ 1 = 1 := by
  ext l : 2
  simp [singleEqGrpOver, grpOverEqSingle]
theorem mulIdentity_487 (f f' : Module.End R (ℕ →₀ R)) : endInProof_16 φ (f * f') = endInProof_16 φ f * endInProof_16 φ f' := by
  ext l : 2
  simp [singleEqGrpOver, grpOverIdentity_15]
theorem linearMapIdentity_29 {f f' : Module.End R (ℕ →₀ R)} (h : f ∘ₗ f' = LinearMap.id) :
    endInProof_16 φ f ∘ₗ endInProof_16 φ f' = LinearMap.id :=
  (mulIdentity_487 φ f f').symm.trans ((congrArg (endInProof_16 φ) h).trans (oneIdentity_99 φ))
def linearEquivOfLinearMap (g : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R)) : (ℕ →₀ K) ≃ₗ[K] (ℕ →₀ K) :=
  LinearEquiv.ofLinearMap (endInProof_16 φ g.toLinearMap) (endInProof_16 φ g.symm.toLinearMap)
    (linearMapIdentity_29 φ g.comp_symm) (linearMapIdentity_29 φ g.symm_comp)
theorem toLinearMapIdentity_4 (g : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R)) (a : ℕ →₀ K) : linearEquivOfLinearMap φ g a = endInProof_16 φ g.toLinearMap a := rfl

structure SecNilIsNilpotentSecData where
  sec : K → R
  hSecEqZero : sec 0 = 0
  mvPowerSeriesMembership : sec 1 = 1
  hSecEqC : ∀ c, φ (sec c) = c
  π : R
  nil : IsNilpotent π
  dvd : ∀ x, φ x = 0 → π ∣ x

variable {φ} (T : SecNilIsNilpotentSecData φ)
def SecNilIsNilpotentSecData.lift (a : ℕ →₀ K) : ℕ →₀ R := a.mapRange T.sec T.hSecEqZero
theorem SecNilIsNilpotentSecData.grpOverEqA (a : ℕ →₀ K) : grpOver φ (T.lift a) = a := by ext; simp [grpOver, SecNilIsNilpotentSecData.lift, T.hSecEqC]
theorem SecNilIsNilpotentSecData.liftEqSingle (l : ℕ) : T.lift (single l 1) = single l 1 := by simp [SecNilIsNilpotentSecData.lift, T.mvPowerSeriesMembership]
theorem SecNilIsNilpotentSecData.liftSubsetSupport (a : ℕ →₀ K) : (T.lift a).support ⊆ a.support := support_mapRange

theorem SecNilIsNilpotentSecData.existsAlgebraMapRange {a : ℕ →₀ R} (h : grpOver φ a = 0) : ∃ b, a = T.π • b := by
  have dvd : ∀ l, ∃ c, a l = T.π * c := fun l => T.dvd _ (by simpa [grpOver] using DFunLike.congr_fun h l)
  choose c hc using dvd
  classical
  refine ⟨onFinset a.support (fun l => if l ∈ a.support then c l else 0) fun l hl => by_contra fun h =>
    hl (ite_eq_right h), Finsupp.ext fun l => ?_⟩
  rw [Finsupp.smul_apply, onFinset_apply]
  split_ifs with hl
  · exact hc l
  · rw [smul_zero, notMem_support_iff.1 hl]

include T in
theorem SecNilIsNilpotentSecData.isUnitInProof_43 {f : Module.End R (ℕ →₀ R)} (h : endInProof_16 φ f = 1) : IsUnit f := by
  have step : ∀ a, ∃ b, (f - 1) a = T.π • b := fun a => T.existsAlgebraMapRange <| by
    have := grpOverIdentity_15 φ f a
    rw [h] at this
    ext l
    simpa [grpOver, sub_eq_zero] using (DFunLike.congr_fun this l).symm
  have pow : ∀ k a, ∃ b, ((f - 1) ^ k) a = T.π ^ k • b := fun k a => by
    induction k with
    | zero => exact ⟨a, by simp⟩
    | succ k ih =>
      obtain ⟨b, hb⟩ := ih
      obtain ⟨c, hc⟩ := step b
      exact ⟨c, by rw [pow_succ', Module.End.mul_apply, hb, map_smul, hc, smul_smul, pow_succ]⟩
  obtain ⟨k, hk⟩ := T.nil
  have nil : IsNilpotent (f - 1) := ⟨k, LinearMap.ext fun a => by
    obtain ⟨b, hb⟩ := pow k a
    rw [hb, hk, zero_smul, LinearMap.zero_apply]⟩
  simpa using nil.isUnit_add_one

include T in
theorem SecNilIsNilpotentSecData.algebraMapEqAeval (h : (ℕ →₀ K) ≃ₗ[K] (ℕ →₀ K)) (v : ℕ → ℕ →₀ R) (hvImpl : ∀ l, grpOver φ (v l) = h (single l 1)) :
    ∃ g : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R), linearEquivOfLinearMap φ g = h ∧ ∀ l, g (single l 1) = v l := by
  let f : Module.End R (ℕ →₀ R) := linearCombination R v
  let f' : Module.End R (ℕ →₀ R) := linearCombination R fun l => T.lift (h.symm (single l 1))
  have hf : endInProof_16 φ f = h.toLinearMap := by
    ext l : 2
    simp [singleEqGrpOver, f, hvImpl]
  have hf' : endInProof_16 φ f' = h.symm.toLinearMap := by
    ext l : 2
    simp [singleEqGrpOver, f', T.grpOverEqA]
  have right : IsUnit (f * f') := T.isUnitInProof_43 (by rw [mulIdentity_487, hf, hf']; ext; simp)
  have left : IsUnit (f' * f) := T.isUnitInProof_43 (by rw [mulIdentity_487, hf, hf']; ext; simp)
  rw [Module.End.isUnit_iff] at right left
  have bij : Function.Bijective f := ⟨.of_comp (f := f') left.1, .of_comp (g := f') right.2⟩
  refine ⟨LinearEquiv.ofBijective f bij, LinearEquiv.toLinearMap_injective hf, fun l => by simp [f]⟩
end Reduction

theorem atTopIdentity_3 {K σ : Type} [Field K] [Finite σ] (a : σ → ℕ →₀ K) (h : LinearIndependent K a)
    (i : σ ↪ ℕ) : ∃ g : (ℕ →₀ K) ≃ₗ[K] (ℕ →₀ K), (∀ᶠ n in atTop, g (single n 1) = single n 1) ∧
      ∀ l, g (single (i l) 1) = a l := by
  obtain ⟨s, hs⟩ : ∃ s : Finset ℕ, ∀ l, (a l).support ⊆ s ∧ i l ∈ s := by
    cases nonempty_fintype σ
    refine ⟨Finset.univ.biUnion fun l => insert (i l) (a l).support, fun l => ⟨fun k hk => ?_, ?_⟩⟩
    · exact Finset.mem_biUnion.2 ⟨l, Finset.mem_univ l, Finset.mem_insert_of_mem hk⟩
    · exact Finset.mem_biUnion.2 ⟨l, Finset.mem_univ l, Finset.mem_insert_self _ _⟩
  let V := supported K K (s : Set ℕ)
  let C := supported K K (s : Set ℕ)ᶜ
  have compl : IsCompl V C := ⟨disjoint_supported_supported disjoint_compl_right, by
    rw [codisjoint_iff, ← supported_union, Set.union_compl_self, supported_univ]⟩
  let v : σ → V := fun l => ⟨single (i l) 1, single_mem_supported K 1 (hs l).2⟩
  let w : σ → V := fun l => ⟨a l, (hs l).1⟩
  have hvImpl : LinearIndependent K v :=
    .of_comp V.subtype ((linearIndependent_single_one K ℕ).comp i i.injective)
  have hw : LinearIndependent K w := .of_comp V.subtype h
  have : FiniteDimensional K (Submodule.span K (Set.range v)) := .span_of_finite _ (Set.finite_range v)
  obtain ⟨g₀, hg₀⟩ := Submodule.exists_linearEquiv_restrict_eq
    ((Module.Basis.span hvImpl).equiv (Module.Basis.span hw) (Equiv.refl σ))
  have move : ∀ l, g₀ (v l) = w l := fun l => by
    have := hg₀ (Module.Basis.span hvImpl l)
    rw [Module.Basis.equiv_apply, Module.Basis.span_apply, Module.Basis.span_apply] at this
    exact this.symm
  let E := V.prodEquivOfIsCompl C compl
  refine ⟨E.symm ≪≫ₗ g₀.prodCongr (.refl K C) ≪≫ₗ E, ?_, fun l => ?_⟩
  · filter_upwards [s.eventually_cofinite_notMem.filter_mono Nat.cofinite_eq_atTop.ge] with n hn
    have := Submodule.prodEquivOfIsCompl_symm_apply_right V C compl ⟨single n 1, single_mem_supported K 1 hn⟩
    simp only [LinearEquiv.trans_apply, E]
    rw [this]
    simp
  · have := Submodule.prodEquivOfIsCompl_symm_apply_left V C compl (v l)
    simp only [LinearEquiv.trans_apply, E]
    rw [this]
    simp [move, w]

end ArithmeticProofFramework.ResidueGeometry.SymmCompCompSymmTheory
