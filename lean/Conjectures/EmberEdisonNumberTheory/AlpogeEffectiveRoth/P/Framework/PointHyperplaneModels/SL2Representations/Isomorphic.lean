module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.AddLeMax
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.RatFuncDenom
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.SpecialLinearGroupUnits

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open Matrix TensorProduct
variable {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W]

structure EndSpecialLinearGroupRangeRatFunc (K W : Type) [Field K] [AddCommGroup W] [Module K W] (n : ℕ) where
  π : ℤ → Module.End K W
  U : ℕ → Module.End K W
  V : ℕ → Module.End K W
  ρ : SpecialLinearGroup (Fin 2) K →* (Module.End K W)ˣ
  hRangeIdentity_2 : ∀ α, (ρ (specialLinearGroup_3 α)).1 = ∑ l ∈ Finset.range (2 * n + 1), α ^ l • U l
  hRangeIdentity : ∀ β, (ρ (specialLinearGroup β)).1 = ∑ l ∈ Finset.range (2 * n + 1), β ^ l • V l
  hIcoIdentity : ∀ t : Kˣ, (ρ (specialLinearGroup_2 t)).1 = ∑ i ∈ Finset.Ico (-(n : ℤ)) n, (t : K) ^ (-2 * i - 1) • π i
def ElimIntDegreeCondition (s : OnePoint K) (r : RatFunc K) : Prop := s.elim (r.intDegree ≤ 0) fun c => r.denom.eval c ≠ 0
def submoduleRatFunc_2 (s : OnePoint K) (S : Submodule K W) : Submodule K (RatFunc K ⊗[K] W) :=
  Submodule.span K {w | ∃ r x, ElimIntDegreeCondition s r ∧ x ∈ S ∧ w = r ⊗ₜ x}
def OnePointSubmoduleCondition (c : K) (w : RatFunc K ⊗[K] W) (x : W) : Prop :=
  ∃ w' ∈ submoduleRatFunc_2 (c : OnePoint K) (⊤ : Submodule K W), w = 1 ⊗ₜ x + (RatFunc.X - RatFunc.C c) • w'
private theorem iffElimIffOnePoint {s : OnePoint K} {r : RatFunc K} : ElimIntDegreeCondition s r ↔ r ∈ ContractIntDegreeNegTheory.idealMemAdjoin s := ContractIntDegreeNegTheory.elimIff_6.symm
private theorem submoduleSubsetSpanMem {s : OnePoint K} {S : Submodule K W} {r : RatFunc K} {x : W} (hr : r ∈ ContractIntDegreeNegTheory.idealMemAdjoin s)
    (hx : x ∈ S) : r ⊗ₜ x ∈ submoduleRatFunc_2 s S := Submodule.subset_span ⟨r, x, iffElimIffOnePoint.2 hr, hx, rfl⟩
private theorem ratFuncMembership_4 {s : OnePoint K} {S : Submodule K W} (f : Module.Dual K W) {w : RatFunc K ⊗[K] W}
    (hw : w ∈ submoduleRatFunc_2 s S) : ContractIntDegreeNegTheory.signType_2 (RatFunc K) f w ∈ ContractIntDegreeNegTheory.idealMemAdjoin s := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨r, x, hr, -, rfl⟩ := hw
    rw [ContractIntDegreeNegTheory.signTypeIdentity_2]
    exact ContractIntDegreeNegTheory.ratFuncSmulEqCMulMem _ (iffElimIffOnePoint.1 hr)
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul k a _ ha => rw [LinearMap.map_smul_of_tower]; exact ContractIntDegreeNegTheory.ratFuncSmulEqCMulMem _ ha
theorem OnePointSubmoduleCondition.isomorphicImpl {c : K} {w : RatFunc K ⊗[K] W} {x x' : W} (h : OnePointSubmoduleCondition c w x) (h' : OnePointSubmoduleCondition c w x') :
    x = x' := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨u', hu', e⟩ := h'
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
  intro f
  have e' := congrArg (ContractIntDegreeNegTheory.signType_2 (RatFunc K) f) e
  simp only [map_add, map_smul, ContractIntDegreeNegTheory.signTypeIdentity_2, smul_eq_mul, RatFunc.smul_eq_C_mul, mul_one] at e'
  refine ContractIntDegreeNegTheory.aEqZero_11 (c := c) (sub_mem (ratFuncMembership_4 f hu') (ratFuncMembership_4 f hu)) ?_
  rw [map_sub, map_sub]
  linear_combination e'
def EndSpecialLinearGroupRangeRatFunc.DerivationIntermediateFieldCondition {n : ℕ} (R : EndSpecialLinearGroupRangeRatFunc K W n) (S : Submodule K W) : Prop :=
  ∀ l, (∀ x ∈ S, R.U l x ∈ S) ∧ ∀ x ∈ S, R.V l x ∈ S
private theorem baseChangeMembership_2 {s : OnePoint K} {S : Submodule K W} {r : RatFunc K} (hr : r ∈ ContractIntDegreeNegTheory.idealMemAdjoin s)
    {T : Module.End K W} (hT : ∀ x ∈ S, T x ∈ S) {w : RatFunc K ⊗[K] W} (hw : w ∈ submoduleRatFunc_2 s S) :
    r • T.baseChange (RatFunc K) w ∈ submoduleRatFunc_2 s S := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨r', x, hr', hx, rfl⟩ := hw
    rw [LinearMap.baseChange_tmul, smul_tmul', smul_eq_mul]
    exact submoduleSubsetSpanMem (mul_mem hr (iffElimIffOnePoint.1 hr')) (hT x hx)
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, smul_add]; exact add_mem ha hb
  | smul k a _ ha => rw [LinearMap.map_smul_of_tower, smul_comm]; exact Submodule.smul_mem _ _ ha
private theorem rangeMembership_14 {s : OnePoint K} {S : Submodule K W} {r : RatFunc K} (hr : r ∈ ContractIntDegreeNegTheory.idealMemAdjoin s) (N : ℕ)
    {T : ℕ → Module.End K W} (hT : ∀ l, ∀ x ∈ S, T l x ∈ S) {w : RatFunc K ⊗[K] W} (hw : w ∈ submoduleRatFunc_2 s S) :
    (∑ l ∈ Finset.range N, r ^ l • (T l).baseChange (RatFunc K)) w ∈ submoduleRatFunc_2 s S := by
  rw [LinearMap.sum_apply]
  exact sum_mem fun l _ => baseChangeMembership_2 (pow_mem hr l) (hT l) hw
private theorem OnePointSubmoduleCondition.aevalIff (c : K) : OnePointSubmoduleCondition c (0 : RatFunc K ⊗[K] W) 0 := ⟨0, zero_mem _, by simp⟩
private theorem OnePointSubmoduleCondition.add {c : K} {w w' : RatFunc K ⊗[K] W} {x x' : W} (h : OnePointSubmoduleCondition c w x) (h' : OnePointSubmoduleCondition c w' x') :
    OnePointSubmoduleCondition c (w + w') (x + x') := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨u', hu', rfl⟩ := h'
  exact ⟨u + u', add_mem hu hu', by rw [tmul_add, smul_add]; abel⟩
private theorem OnePointSubmoduleCondition.baseChangeRatFunc_2 {c : K} (r : ContractIntDegreeNegTheory.idealMemAdjoin (c : OnePoint K)) (T : Module.End K W)
    {w : RatFunc K ⊗[K] W} {x : W} (h : OnePointSubmoduleCondition c w x) :
    OnePointSubmoduleCondition c (r.1 • T.baseChange (RatFunc K) w) (ContractIntDegreeNegTheory.ev c r • T x) := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨r', hr', e⟩ := ContractIntDegreeNegTheory.evalEqZero_17 r
  refine ⟨r' ⊗ₜ T x + r.1 • T.baseChange (RatFunc K) u,
    add_mem (submoduleSubsetSpanMem hr' trivial) (baseChangeMembership_2 r.2 (fun _ _ => Submodule.mem_top) hu), ?_⟩
  have e' : r.1 • ((1 : RatFunc K) ⊗ₜ[K] T x) = 1 ⊗ₜ (ContractIntDegreeNegTheory.ev c r • T x) + (RatFunc.X - RatFunc.C c) • (r' ⊗ₜ T x) := by
    rw [← smul_tmul, smul_tmul', smul_tmul', ← add_tmul, RatFunc.smul_eq_C_mul, smul_eq_mul, smul_eq_mul, mul_one,
      mul_one, ← e]
  rw [map_add, map_smul, LinearMap.baseChange_tmul, smul_add, smul_add, e', smul_comm r.1, add_assoc]
private theorem OnePointSubmoduleCondition.rootIff {c : K} (r : ContractIntDegreeNegTheory.idealMemAdjoin (c : OnePoint K)) (N : ℕ) (T : ℕ → Module.End K W)
    {w : RatFunc K ⊗[K] W} {x : W} (h : OnePointSubmoduleCondition c w x) :
    OnePointSubmoduleCondition c ((∑ l ∈ Finset.range N, r.1 ^ l • (T l).baseChange (RatFunc K)) w)
      ((∑ l ∈ Finset.range N, ContractIntDegreeNegTheory.ev c r ^ l • T l) x) := by
  induction N with
  | zero => simpa using OnePointSubmoduleCondition.aevalIff c
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, LinearMap.add_apply, LinearMap.add_apply]
    have := h.baseChangeRatFunc_2 (r ^ N) (T N)
    rw [map_pow] at this
    exact ih.add this
private theorem subgroupClosure_2 {A : Type} [CommRing A] [IsLocalRing A]
    {p : SpecialLinearGroup (Fin 2) A → Prop} (hl : ∀ a, p (specialLinearGroup_3 a)) (hu : ∀ a, p (specialLinearGroup a))
    (hm : ∀ g h, p g → p h → p (g * h)) (g : SpecialLinearGroup (Fin 2) A) : p g := by
  have h₀ : specialLinearGroup_3 (0 : A) = 1 := by simpa using ContractIntDegreeNegTheory.addEqMul_23 (0 : A) 0
  have h₀' : specialLinearGroup (0 : A) = 1 := by simpa using ContractIntDegreeNegTheory.addEqMul_18 (0 : A) 0
  have hg : g ∈ Subgroup.closure (Set.range (specialLinearGroup_3 (A := A)) ∪ Set.range specialLinearGroup) := by
    rw [subgroupClosure]; trivial
  induction hg using Subgroup.closure_induction'' with
  | mem x hx => obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := hx; exacts [hl a, hu a]
  | inv_mem x hx =>
    obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := hx
    · rw [inv_eq_of_mul_eq_one_right (b := specialLinearGroup_3 (-a)) (by rw [← ContractIntDegreeNegTheory.addEqMul_23, add_neg_cancel, h₀])]
      exact hl _
    · rw [inv_eq_of_mul_eq_one_right (b := specialLinearGroup (-a)) (by rw [← ContractIntDegreeNegTheory.addEqMul_18, add_neg_cancel, h₀'])]
      exact hu _
  | one => exact h₀ ▸ hl 0
  | mul x y _ _ hx hy => exact hm x y hx hy
private theorem exists_liftImpl {s : OnePoint K} (g : SpecialLinearGroup (Fin 2) (RatFunc K))
    (hg : ∀ i j, ElimIntDegreeCondition s (g i j)) :
    ∃ g' : SpecialLinearGroup (Fin 2) (ContractIntDegreeNegTheory.idealMemAdjoin s), SpecialLinearGroup.map (ContractIntDegreeNegTheory.idealMemAdjoin s).subtype g' = g := by
  refine ⟨⟨Matrix.of fun i j => ⟨g i j, iffElimIffOnePoint.1 (hg i j)⟩, ?_⟩, rfl⟩
  apply (ContractIntDegreeNegTheory.idealMemAdjoin s).subtype_injective
  rw [RingHom.map_det, map_one]
  exact g.det_coe
private def EndSpecialLinearGroupRangeRatFunc.rep {n : ℕ} (R : EndSpecialLinearGroupRangeRatFunc K W n) : ContractIntDegreeNegTheory.InlCondition K (Module.End K W) where
  ρ := R.ρ
  u := ⟨2 * n + 1, R.U, fun a => R.ρ (specialLinearGroup_3 a), fun a b => by rw [ContractIntDegreeNegTheory.addEqMul_23, map_mul], R.hRangeIdentity_2⟩
  v := ⟨2 * n + 1, R.V, fun a => R.ρ (specialLinearGroup a), fun a b => by rw [ContractIntDegreeNegTheory.addEqMul_18, map_mul], R.hRangeIdentity⟩
  hEqInProof_16 _ := rfl
  hEqInProof_19 _ := rfl
private theorem EndSpecialLinearGroupRangeRatFunc.specialLinearGroupEqIco [Infinite K] {n : ℕ} (R : EndSpecialLinearGroupRangeRatFunc K W n) (F : Type) [Field F] [Algebra K F] :
    ∃ ϱ : SpecialLinearGroup (Fin 2) F →* (Module.End F (F ⊗[K] W))ˣ,
      (∀ g : SpecialLinearGroup (Fin 2) K,
        (ϱ (SpecialLinearGroup.map (algebraMap K F) g)).1 = (R.ρ g).1.baseChange F) ∧
      (∀ α, (ϱ (specialLinearGroup_3 α)).1 = ∑ l ∈ Finset.range (2 * n + 1), α ^ l • (R.U l).baseChange F) ∧
      (∀ β, (ϱ (specialLinearGroup β)).1 = ∑ l ∈ Finset.range (2 * n + 1), β ^ l • (R.V l).baseChange F) ∧
      ∀ t : Fˣ, (ϱ (specialLinearGroup_2 t)).1 = ∑ i ∈ Finset.Ico (-(n : ℤ)) n, (t : F) ^ (-2 * i - 1) • (R.π i).baseChange F := by
  obtain ⟨ϱ, hu, hvImpl, hd, hc⟩ := R.rep.intermediateFieldEqAlgebraMap F
  let Θ := LinearMap.tensorProductEnd K F W
  have hΘ : ∀ (r : F) (T : Module.End K W), Θ (r ⊗ₜ T) = r • T.baseChange F := fun _ _ => rfl
  have hLamBound_3 : ∀ g, (((Units.map (Θ : _ →* Module.End F (F ⊗[K] W))).comp ϱ) g).1 = Θ (ϱ g).1 := fun _ => rfl
  refine ⟨(Units.map (Θ : _ →* Module.End F (F ⊗[K] W))).comp ϱ, fun g => ?_, fun a => ?_, fun b => ?_, fun t => ?_⟩
  · rw [hLamBound_3, hc, ContractIntDegreeNegTheory.algebraMapIdentity_75, hΘ, one_smul]; rfl
  · rw [hLamBound_3, hu, ContractIntDegreeNegTheory.RangeSpecialLinearGroupData.isUnitUnitsEq, ContractIntDegreeNegTheory.RangeSpecialLinearGroupData.powerSeriesEqTeichmuller, map_sum]
    exact Finset.sum_congr rfl fun l _ => hΘ _ _
  · rw [hLamBound_3, hvImpl, ContractIntDegreeNegTheory.RangeSpecialLinearGroupData.isUnitUnitsEq, ContractIntDegreeNegTheory.RangeSpecialLinearGroupData.powerSeriesEqTeichmuller, map_sum]
    exact Finset.sum_congr rfl fun l _ => hΘ _ _
  · rw [hLamBound_3, hd, R.rep.sumIdentity_134 _ (fun i => -2 * i - 1) R.π R.hIcoIdentity, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hΘ, Units.val_zpow_eq_zpow_val]
theorem EndSpecialLinearGroupRangeRatFunc.intermediateFieldEqAlgebraMap [Infinite K] {n : ℕ} (R : EndSpecialLinearGroupRangeRatFunc K W n) :
    ∃ ϱ : SpecialLinearGroup (Fin 2) (RatFunc K) →* (Module.End (RatFunc K) (RatFunc K ⊗[K] W))ˣ,
      (∀ g : SpecialLinearGroup (Fin 2) K,
        (ϱ (SpecialLinearGroup.map (algebraMap K (RatFunc K)) g)).1 = (R.ρ g).1.baseChange (RatFunc K)) ∧
      (∀ β, (ϱ (specialLinearGroup β)).1 = ∑ l ∈ Finset.range (2 * n + 1), β ^ l • (R.V l).baseChange (RatFunc K)) ∧
      (∀ t : (RatFunc K)ˣ, (ϱ (specialLinearGroup_2 t)).1 =
        ∑ i ∈ Finset.Ico (-(n : ℤ)) n, (t : RatFunc K) ^ (-2 * i - 1) • (R.π i).baseChange (RatFunc K)) ∧
      (∀ s (g : SpecialLinearGroup (Fin 2) (RatFunc K)), (∀ i j, ElimIntDegreeCondition s (g i j)) → ∀ S, R.DerivationIntermediateFieldCondition S →
        ∀ w ∈ submoduleRatFunc_2 s S, (ϱ g).1 w ∈ submoduleRatFunc_2 s S) ∧
      ∀ (c : K) (g : SpecialLinearGroup (Fin 2) (RatFunc K)) (g₀ : SpecialLinearGroup (Fin 2) K),
        (∀ i j, ElimIntDegreeCondition (c : OnePoint K) (g i j) ∧ g₀ i j = RatFunc.eval (RingHom.id K) c (g i j)) →
        ∀ w x, OnePointSubmoduleCondition c w x → OnePointSubmoduleCondition c ((ϱ g).1 w) ((R.ρ g₀).1 x) := by
  obtain ⟨ϱ, hc, hu, hvImpl, hd⟩ := R.specialLinearGroupEqIco (RatFunc K)
  refine ⟨ϱ, hc, hvImpl, hd, fun s g hg S hS => ?_, fun c g g₀ hg => ?_⟩
  · obtain ⟨g, rfl⟩ := exists_liftImpl g hg
    clear hg
    induction g using subgroupClosure_2 with
    | hl a =>
      intro w hw
      rw [ContractIntDegreeNegTheory.specialLinearGroupIdentity, hu]
      exact rangeMembership_14 a.2 _ (fun l => (hS l).1) hw
    | hu a =>
      intro w hw
      rw [ContractIntDegreeNegTheory.specialLinearGroupIdentity_2, hvImpl]
      exact rangeMembership_14 a.2 _ (fun l => (hS l).2) hw
    | hm g h hg hh =>
      intro w hw
      rw [map_mul, map_mul]
      exact hg _ (hh w hw)
  · obtain ⟨g, rfl⟩ := exists_liftImpl g fun i j => (hg i j).1
    obtain rfl : g₀ = SpecialLinearGroup.map (ContractIntDegreeNegTheory.ev c) g := by
      ext i j
      exact (hg i j).2
    clear hg
    induction g using subgroupClosure_2 with
    | hl a =>
      intro w x hw
      rw [ContractIntDegreeNegTheory.specialLinearGroupIdentity, ContractIntDegreeNegTheory.specialLinearGroupIdentity, hu, R.hRangeIdentity_2]
      exact hw.rootIff a _ _
    | hu a =>
      intro w x hw
      rw [ContractIntDegreeNegTheory.specialLinearGroupIdentity_2, ContractIntDegreeNegTheory.specialLinearGroupIdentity_2, hvImpl, R.hRangeIdentity]
      exact hw.rootIff a _ _
    | hm g h hg hh =>
      intro w x hw
      rw [map_mul, map_mul, map_mul, map_mul]
      exact hg _ _ (hh w x hw)
end ArithmeticProofFramework.ResidueGeometry
