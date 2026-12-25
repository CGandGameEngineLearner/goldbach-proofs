module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction
variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {σ : Type} {s : Finset σ} {u v : σ → X}

@[simp] theorem spanEqZero (u : σ → X) : boxSum ∅ u = 0 := by simp [boxSum]
@[simp] theorem spanIdentity_8 (a : σ) (u : σ → X) : boxSum {a} u = u a := by simp [boxSum]
theorem spanIdentity (h : ∀ i ∈ s, u i = v i) : boxSum s u = boxSum s v := by
  rw [boxSum, boxSum, List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]
theorem spanIdentity_3 (c : ℝ≥0) (s : Finset σ) (u : σ → X) : c • boxSum s u = boxSum s fun i => c • u i := by
  unfold boxSum
  induction s.toList with
  | nil => exact RadialMetricAction.valueEqZero_10 c
  | cons a l ih => rw [List.map_cons, List.foldr_cons, boxIdentity, ih, List.map_cons, List.foldr_cons]
theorem spanEqZero_3 (h : ∀ i ∈ s, u i = 0) : boxSum s u = 0 := by
  rw [spanIdentity (v := fun i => (0 : ℝ≥0) • u i) fun i hi => by rw [h i hi, RadialMetricAction.valueEqZero_10], ← spanIdentity_3,
    RadialMetricAction.valueEqZero_3]

end ArithmeticProofFramework.ResidueGeometry

namespace ArithmeticProofFramework.RadialMetricAction.SmulBoxMatrixInfixlData
open ResidueGeometry
variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {σ : Type} {s : Finset σ} {u v : σ → X} {𝒦 : Set X}
  (h : SmulBoxMatrixInfixlData 𝒦)
include h

theorem coneGen : SmulBoxSpanDisjointUnionRightData 𝒦 := ⟨h.zero, h.smul, h.box⟩
theorem spanMembership (hu : ∀ i ∈ s, u i ∈ 𝒦) : boxSum s u ∈ 𝒦 := h.coneGen.spanInProof hu
theorem elimCone {setInProof_5 : Set X} (h' : SmulBoxSpanDisjointUnionRightData setInProof_5) (sub : setInProof_5 ⊆ 𝒦) : SmulBoxMatrixInfixlData setInProof_5 :=
  ⟨h'.zero, h'.smul, h'.box, fun x hx y hy z hz => h.add x (sub hx) y (sub hy) z (sub hz)⟩
set_option linter.unusedSectionVars false in
theorem ext {x y : X} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦) (e : ∀ z ∈ 𝒦, conePairing z x = conePairing z y) : x = y := by
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
  rw [integrableOnEqIoi, ← matrixEqPow, ← matrixEqPow, ← e y hy, e x hx, matrixIdentity y x]
  ring
theorem matrixBound_2 {z : X} (hz : z ∈ 𝒦) (hu : ∀ i ∈ s, u i ∈ 𝒦) : conePairing z (boxSum s u) = ∑ i ∈ s, conePairing z (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    rw [spanIdentity_4 h ha hu, h.add _ (hu a (Finset.mem_insert_self a s)) _ (h.spanMembership hs) z hz, ih hs,
      Finset.sum_insert ha]
theorem spanIdentity_5 (hu : ∀ i ∈ s, u i ∈ 𝒦) (hvImpl : ∀ i ∈ s, v i ∈ 𝒦) :
    boxSum s (fun i => u i ⊞₂ v i) = boxSum s u ⊞₂ boxSum s v := by
  have huv : ∀ i ∈ s, u i ⊞₂ v i ∈ 𝒦 := fun i hi => h.box _ (hu i hi) _ (hvImpl i hi)
  refine h.ext (h.spanMembership huv) (h.box _ (h.spanMembership hu) _ (h.spanMembership hvImpl)) fun z hz => ?_
  rw [h.add _ (h.spanMembership hu) _ (h.spanMembership hvImpl) z hz, h.matrixBound_2 hz huv, h.matrixBound_2 hz hu, h.matrixBound_2 hz hvImpl,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi => h.add _ (hu i hi) _ (hvImpl i hi) z hz
theorem spanIdentity_9 {a : σ} (ha : a ∈ s) (hu : u a ∈ 𝒦) (h0 : ∀ i ∈ s, i ≠ a → u i = 0) : boxSum s u = u a := by
  have mem : ∀ i ∈ s, u i ∈ 𝒦 := fun i hi => (eq_or_ne i a).elim (· ▸ hu) fun e => h0 i hi e ▸ h.zero
  refine h.ext (h.spanMembership mem) hu fun z hz => ?_
  rw [h.matrixBound_2 hz mem, Finset.sum_eq_single_of_mem a ha fun i hi e => by rw [h0 i hi e, matrixEqZero]]
theorem spanIdentity_15 {τ : Type} [Fintype σ] [Fintype τ] {w : σ × τ → X} (hw : ∀ q, w q ∈ 𝒦) :
    boxSum Finset.univ w = boxSum Finset.univ fun a => boxSum Finset.univ fun b => w (a, b) := by
  have inner : ∀ a, (boxSum Finset.univ fun b => w (a, b)) ∈ 𝒦 := fun a => h.spanMembership fun b _ => hw _
  refine h.ext (h.spanMembership fun q _ => hw q) (h.spanMembership fun a _ => inner a) fun z hz => ?_
  rw [h.matrixBound_2 hz fun q _ => hw q, h.matrixBound_2 hz fun a _ => inner a, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => (h.matrixBound_2 hz fun b _ => hw _).symm
theorem spanIdentity_38 {n : ℕ} {w : ℕ → X} (hw : ∀ i < n, w i ∈ 𝒦) :
    boxSum (Finset.range n) w = boxSum Finset.univ fun i : Fin n => w i := by
  have hr : ∀ i ∈ Finset.range n, w i ∈ 𝒦 := fun i hi => hw i (Finset.mem_range.1 hi)
  refine h.ext (h.spanMembership hr) (h.spanMembership fun i _ => hw i i.2) fun z hz => ?_
  rw [h.matrixBound_2 hz hr, h.matrixBound_2 hz fun (i : Fin n) _ => hw i i.2, Finset.sum_range]
theorem spanIdentity_19 {τ : Type} [Fintype σ] [Fintype τ] (i : τ ↪ σ) (hu : ∀ a, u a ∈ 𝒦)
    (h0 : ∀ a ∉ Set.range i, u a = 0) : boxSum Finset.univ u = boxSum Finset.univ (u ∘ i) := by
  refine h.ext (h.spanMembership fun a _ => hu a) (h.spanMembership fun b _ => hu _) fun z hz => ?_
  rw [h.matrixBound_2 hz fun a _ => hu a, h.matrixBound_2 (u := u ∘ i) hz fun b _ => hu _]
  exact (Fintype.sum_of_injective i i.injective _ _ (fun a ha => by rw [h0 a ha, matrixEqZero]) fun _ => rfl).symm
theorem elimBoxEq_2 {a b c d : X} (ha : a ∈ 𝒦) (hb : b ∈ 𝒦) (hc : c ∈ 𝒦) (hd : d ∈ 𝒦) :
    (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (a ⊞₂ c) ⊞₂ (b ⊞₂ d) := by
  have hab := h.box a ha b hb
  have hcd := h.box c hc d hd
  have hac := h.box a ha c hc
  have hbdImpl := h.box b hb d hd
  refine h.ext (h.box _ hab _ hcd) (h.box _ hac _ hbdImpl) fun z hz => ?_
  rw [h.add _ hab _ hcd z hz, h.add _ hac _ hbdImpl z hz, h.add a ha b hb z hz, h.add c hc d hd z hz,
    h.add a ha c hc z hz, h.add b hb d hd z hz]
  ring
theorem spanIdentity_6 [Fintype σ] [DecidableEq σ] {a b : σ} (hab : a ≠ b) (hu : ∀ i, u i ∈ 𝒦) :
    boxSum Finset.univ u = (u a ⊞₂ u b) ⊞₂ boxSum ((Finset.univ.erase a).erase b) u := by
  have hb : b ∈ Finset.univ.erase a := by simp [hab.symm]
  rw [h.elimInProof (hu a) (hu b) (h.spanMembership fun i _ => hu i),
    ← spanIdentity_4 h (Finset.notMem_erase b _) fun i _ => hu i, Finset.insert_erase hb,
    ← spanIdentity_4 h (Finset.notMem_erase a _) fun i _ => hu i, Finset.insert_erase (Finset.mem_univ a)]

end ArithmeticProofFramework.RadialMetricAction.SmulBoxMatrixInfixlData
