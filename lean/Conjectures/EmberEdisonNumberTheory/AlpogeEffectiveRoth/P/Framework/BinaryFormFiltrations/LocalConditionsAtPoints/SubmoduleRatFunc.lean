module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.BaseChange

@[expose] public section

open Polynomial TensorProduct Matrix
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.RatFuncOnePointTheory
variable {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W] {m : ℕ}

def SpecialLinearGroupRatFuncCondition (s : OnePoint K) (g : SpecialLinearGroup (Fin 2) (RatFunc K)) : Prop := ∀ i j, g i j ∈ idealMvPowerSeries s
abbrev coeffEqSupport (g : SpecialLinearGroup (Fin 2) K) : SpecialLinearGroup (Fin 2) (RatFunc K) :=
  SpecialLinearGroup.map (algebraMap K (RatFunc K)) g
def ratFunc_34 (c : K) (n : ℕ) : (RatFunc K)ˣ := Units.mk0 (aevalIdentity c ^ n) (pow_ne_zero n (aevalIdentityNeZero c))
def ratFunc_23 (K : Type) [Field K] (n : ℕ) : (RatFunc K)ˣ := Units.mk0 (RatFunc.X ^ n) (pow_ne_zero n RatFunc.X_ne_zero)

structure NullCondition {k : ℕ} (b : Fin k → K) (κ : Fin k → SpecialLinearGroup (Fin 2) K) (n : Fin k → ℕ) (G : ℕ)
    (g : SpecialLinearGroup (Fin 2) (RatFunc K)) : Prop where
  node : ∀ v, ∃ r, SpecialLinearGroupRatFuncCondition (b v : OnePoint K) r ∧ g = coeffEqSupport (κ v) * specialLinearGroup_2 (ratFunc_34 (b v) (n v)) * r
  off : ∀ s : K, (∀ v, s ≠ b v) → SpecialLinearGroupRatFuncCondition (s : OnePoint K) g
  infty : ∃ r, SpecialLinearGroupRatFuncCondition OnePoint.infty r ∧ g = r * specialLinearGroup_2 (ratFunc_23 K G)

structure InlCondition (K W : Type) [Field K] [AddCommGroup W] [Module K W] (m : ℕ) extends EndSpecialLinearGroupRangeRatFunc K W m where
  idem : ∀ i, π i * π i = π i
  supportIdentity : ∀ i j, i ≠ j → π i * π j = 0
  out : ∀ i ∉ Finset.Ico (-(m : ℤ)) m, π i = 0
  hAddEqMul : ∀ i (l : ℕ), π (i + l) * V l = V l * π i
  ϱ : SpecialLinearGroup (Fin 2) (RatFunc K) →* (Module.End (RatFunc K) (RatFunc K ⊗[K] W))ˣ
  hBaseChangeIdentity : ∀ g, (ϱ (coeffEqSupport g)).1 = (ρ g).1.baseChange (RatFunc K)
  hRangeIdentity_3 : ∀ β, (ϱ (specialLinearGroup β)).1 = ∑ l ∈ Finset.range (2 * m + 1), β ^ l • (V l).baseChange (RatFunc K)
  ratFunc_53 : ∀ t : (RatFunc K)ˣ, (ϱ (specialLinearGroup_2 t)).1 =
    ∑ i ∈ Finset.Ico (-(m : ℤ)) m, (t : RatFunc K) ^ (-2 * i - 1) • (π i).baseChange (RatFunc K)
  hMem_12 : ∀ s g, SpecialLinearGroupRatFuncCondition s g → ∀ S, toEndSpecialLinearGroupRangeRatFunc.DerivationIntermediateFieldCondition S → ∀ w ∈ submoduleRatFunc_2 s S, (ϱ g).1 w ∈ submoduleRatFunc_2 s S
  specialLinearGroupRatFunc : ∀ (c : K) (g : SpecialLinearGroup (Fin 2) (RatFunc K)) (g₀ : SpecialLinearGroup (Fin 2) K),
    (∀ i j, ElimIntDegreeCondition (c : OnePoint K) (g i j) ∧ g₀ i j = RatFunc.eval (RingHom.id K) c (g i j)) →
    ∀ w x, OnePointSubmoduleCondition c w x → OnePointSubmoduleCondition c ((ϱ g).1 w) ((ρ g₀).1 x)

namespace InlCondition
variable (R : InlCondition K W m)
abbrev endRatFunc (i : ℤ) : Module.End (RatFunc K) (RatFunc K ⊗[K] W) := (R.π i).baseChange (RatFunc K)

theorem mulIdentity_705 (g g' : SpecialLinearGroup (Fin 2) (RatFunc K)) (w) :
    (R.ϱ (g * g')).1 w = (R.ϱ g).1 ((R.ϱ g').1 w) := by rw [map_mul]; rfl
theorem endMulApply_2 : R.toEndSpecialLinearGroupRangeRatFunc.DerivationIntermediateFieldCondition ⊤ := fun _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩
theorem endMulApplyEq (i j : ℤ) (w) : R.endRatFunc i (R.endRatFunc j w) = if i = j then R.endRatFunc j w else 0 := by
  rw [← Module.End.mul_apply, ← LinearMap.baseChange_mul]
  split_ifs with h
  · rw [h, R.idem]
  · simp [R.supportIdentity i j h]

theorem ratFuncIdentity_4 (t : (RatFunc K)ˣ) {i : ℤ} {w} (h : R.endRatFunc i w = w) :
    (R.ϱ (specialLinearGroup_2 t)).1 w = (t : RatFunc K) ^ (-2 * i - 1) • w := by
  by_cases hi : i ∈ Finset.Ico (-(m : ℤ)) m
  · rw [R.ratFunc_53, LinearMap.sum_apply, Finset.sum_eq_single_of_mem i hi, LinearMap.smul_apply, h]
    intro j _ hj
    rw [← h, LinearMap.smul_apply, R.endMulApplyEq, ite_eq_right hj, smul_zero]
  · obtain rfl : w = 0 := by rw [← h, endRatFunc, R.out i hi]; simp
    simp

variable {R}
theorem nMembershipMem {c : K} {z : ℤ → Submodule K W} (hz : ∀ a, R.toEndSpecialLinearGroupRangeRatFunc.DerivationIntermediateFieldCondition (z a)) {g}
    (hg : SpecialLinearGroupRatFuncCondition (c : OnePoint K) g) {w} (hw : w ∈ submoduleRatFunc c z) : (R.ϱ g).1 w ∈ submoduleRatFunc c z :=
  nMembership_5 _ _ (fun a _ hr _ hx => aevalIdentityMembership_6 a (R.hMem_12 _ g hg _ (hz a) _ (submoduleSubsetSpanMem hr hx))) hw

theorem ratFuncMembership_3 {c : K} {z z' : ℤ → Submodule K W} {κ : SpecialLinearGroup (Fin 2) K} {n : ℕ}
    (hz : ∀ a i, ∀ x ∈ z a, (R.ρ κ).1 (R.π i x) ∈ z' (a + n * (2 * i + 1))) {w} (hw : w ∈ submoduleRatFunc c z) :
    (R.ϱ (coeffEqSupport κ * specialLinearGroup_2 (ratFunc_34 c n))).1 w ∈ submoduleRatFunc c z' := by
  refine nMembership_5 _ _ (fun a r hr x hx => ?_) hw
  rw [R.mulIdentity_705, R.ratFunc_53, R.hBaseChangeIdentity, LinearMap.sum_apply, map_sum, Finset.smul_sum]
  refine sum_mem fun i _ => ?_
  have e : aevalIdentity c ^ (-a) * ((ratFunc_34 c n : (RatFunc K)ˣ) : RatFunc K) ^ (-2 * i - 1) =
      aevalIdentity c ^ (-(a + n * (2 * i + 1))) := by
    rw [ratFunc_34, Units.val_mk0, ← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ (aevalIdentityNeZero c)]
    congr 1; ring
  rw [LinearMap.smul_apply, map_smul, smul_smul, e, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
  exact aevalIdentityMembership_3 _ hr (hz a i x hx)

variable {k : ℕ} {b : Fin k → K} {κ : Fin k → SpecialLinearGroup (Fin 2) K} {n : Fin k → ℕ} {G : ℕ}
  {g : SpecialLinearGroup (Fin 2) (RatFunc K)} {z z' : Fin k → ℤ → Submodule K W}

theorem offNode (hg : NullCondition b κ n G g) (hs : ∀ v a, R.toEndSpecialLinearGroupRangeRatFunc.DerivationIntermediateFieldCondition (z v a))
    (hz : ∀ v a i, ∀ x ∈ z v a, (R.ρ (κ v)).1 (R.π i x) ∈ z' v (a + n v * (2 * i + 1))) {c i : ℤ} {w}
    (hw : mvPowerSeries_2 b z c w) (hi : R.endRatFunc i w = w) : mvPowerSeries_2 b z' (c + G * (2 * i + 1)) ((R.ϱ g).1 w) := by
  refine ⟨fun v => ?_, fun s h => R.hMem_12 _ g (hg.off s h) _ R.endMulApply_2 _ (hw.off s h), ?_⟩
  · obtain ⟨r, hr, rfl⟩ := hg.node v
    rw [R.mulIdentity_705]
    exact ratFuncMembership_3 (hz v) (nMembershipMem (hs v) hr (hw.node v))
  · obtain ⟨r, hr, rfl⟩ := hg.infty
    have e : (RatFunc.X : RatFunc K) ^ (c + G * (2 * i + 1)) * ((ratFunc_23 K G : (RatFunc K)ˣ) : RatFunc K) ^ (-2 * i - 1) =
        RatFunc.X ^ c := by
      rw [ratFunc_23, Units.val_mk0, ← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ RatFunc.X_ne_zero]
      congr 1; ring
    rw [R.mulIdentity_705, R.ratFuncIdentity_4 _ hi, ← map_smul, smul_smul, e]
    exact R.hMem_12 _ r hr _ R.endMulApply_2 _ hw.infty

variable (R b z) in
def submoduleRatFunc_3 (G : ℕ) (c : ℤ) : Submodule (RatFunc K) (RatFunc K ⊗[K] W) :=
  Submodule.span (RatFunc K) {w | ∃ i : ℤ, mvPowerSeries_2 b z (c - G * (2 * i + 1)) w ∧ R.endRatFunc i w = w}

theorem addMembership_29 (hπ : ∀ v a i, ∀ x ∈ z v a, R.π i x ∈ z v a) {c : ℤ} (i : ℤ) {w} (hw : w ∈ gen b z c) :
    R.endRatFunc i w ∈ R.submoduleRatFunc_3 b z G (c + G * (2 * i + 1)) := by
  refine (Submodule.span_le (p := (R.submoduleRatFunc_3 b z G _).comap (R.endRatFunc i))).2 (fun w hw => ?_) hw
  refine Submodule.subset_span ⟨i, ?_, by rw [R.endMulApplyEq, ite_eq_left rfl]⟩
  rw [add_sub_cancel_right]
  exact mvPowerSeries_2.baseChangeImpl hw _ fun v a => hπ v a i

theorem mulMembership_33 (hs : ∀ v a, R.toEndSpecialLinearGroupRangeRatFunc.DerivationIntermediateFieldCondition (z v a)) (t : (RatFunc K)ˣ) (β : RatFunc K) {c : ℤ} {w}
    (hw : w ∈ R.submoduleRatFunc_3 b z G c) : (R.ϱ (specialLinearGroup_2 t * specialLinearGroup β)).1 w ∈ R.submoduleRatFunc_3 b z G c := by
  have hV (l : ℕ) : ∀ w ∈ R.submoduleRatFunc_3 b z G c, (R.V l).baseChange (RatFunc K) w ∈ R.submoduleRatFunc_3 b z G c := by
    refine (Submodule.span_le (p := (R.submoduleRatFunc_3 b z G c).comap _)).2 ?_
    rintro w ⟨i, hw, hi⟩
    refine Submodule.subset_span ⟨i + l, (hw.baseChangeImpl _ fun v a => (hs v a l).2).normLeSingle ?_, ?_⟩
    · have : (0 : ℤ) ≤ G * l := by positivity
      linarith
    · rw [← Module.End.mul_apply, ← LinearMap.baseChange_mul, R.hAddEqMul, LinearMap.baseChange_mul,
        Module.End.mul_apply, hi]
  have hd : ∀ w ∈ R.submoduleRatFunc_3 b z G c, (R.ϱ (specialLinearGroup_2 t)).1 w ∈ R.submoduleRatFunc_3 b z G c := by
    refine (Submodule.span_le (p := (R.submoduleRatFunc_3 b z G c).comap _)).2 ?_
    rintro w ⟨i, hw, hi⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, R.ratFuncIdentity_4 t hi]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hw, hi⟩)
  rw [R.mulIdentity_705, R.hRangeIdentity_3, LinearMap.sum_apply]
  exact hd _ (sum_mem fun l _ => Submodule.smul_mem _ _ (hV l w hw))

theorem mulMemGen (hg : NullCondition b κ n G g) (hs : ∀ v a, R.toEndSpecialLinearGroupRangeRatFunc.DerivationIntermediateFieldCondition (z v a))
    (hπ : ∀ v a i, ∀ x ∈ z v a, R.π i x ∈ z v a)
    (hz : ∀ v a i, ∀ x ∈ z v a, (R.ρ (κ v)).1 (R.π i x) ∈ z' v (a + n v * (2 * i + 1))) (t : (RatFunc K)ˣ)
    (β : RatFunc K) {c : ℤ} (i : ℤ) {w} (hw : w ∈ gen b z c) :
    (R.ϱ (g * (specialLinearGroup_2 t * specialLinearGroup β))).1 (R.endRatFunc i w) ∈ gen b z' (c + G * (2 * i + 1)) := by
  rw [R.mulIdentity_705]
  refine (Submodule.span_le (p := (gen b z' _).comap (R.ϱ g).1)).2 ?_
    (mulMembership_33 hs t β (addMembership_29 (G := G) hπ i hw))
  rintro u ⟨j, hu, hj⟩
  have := offNode hg hs hz hu hj
  rw [sub_add_cancel] at this
  exact Submodule.subset_span this
end InlCondition

end ArithmeticProofFramework.ResidueGeometry.RatFuncOnePointTheory
