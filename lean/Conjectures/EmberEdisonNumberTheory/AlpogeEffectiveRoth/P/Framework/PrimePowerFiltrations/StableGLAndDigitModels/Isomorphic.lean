module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.BoxInner

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {P : Set X} {x y z u u' : X} {φ ψ : X → ℝ}

omit [IsCompleteCAT0 X] in
theorem xEqY_60 (hx : x ∈ P) (hy : y ∈ P) (h : ∀ z ∈ P, conePairing z x = conePairing z y) : x = y := by
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
  rw [integrableOnEqIoi, ← matrixEqPow, ← matrixEqPow, h x hx, ← h y hy, matrixIdentity y x]
  ring

theorem spanMembership_4 {σ A : Type} [AddCommMonoid A] {r : X → A → Prop} (zero : r 0 0)
    (add : ∀ x a y b, r x a → r y b → r (x ⊞₂ y) (a + b)) {s : Finset σ} {u : σ → X} {c : σ → A}
    (h : ∀ i ∈ s, r (u i) (c i)) : r (boxSum s u) (∑ i ∈ s, c i) := by
  have list : ∀ l : List σ, (∀ i ∈ l, r (u i) (c i)) → r ((l.map u).foldr (· ⊞₂ ·) 0) (l.map c).sum := by
    intro l
    induction l with
    | nil => exact fun _ => zero
    | cons a l ih =>
      exact fun hl => add _ _ _ _ (hl a List.mem_cons_self) (ih fun i hi => hl i (List.mem_cons_of_mem a hi))
  rw [← Finset.sum_map_toList]
  exact list _ fun i hi => h i (Finset.mem_toList.1 hi)

theorem grpOverIdentity_6 {Y : Type} [MetricSpace Y] [RadialMetricAction Y] [IsCompleteCAT0 Y] {K : Set X} (hK : IsClosedConvexNonempty K) {f : X → Y}
    (hf : ∀ x ∈ K, ∀ y ∈ K, dist (f x) (f y) = dist x y) {u : ℕ → X} (hu : ∀ i, u i ∈ K) (N : ℕ) :
    f (grpOver u N) = grpOver (fun i => f (u i)) N := by
  have := hK.iccHaveI
  have : Nonempty K := hK.ne.to_subtype
  have h0 : ∀ i ∈ Finset.range (N + 1), (0 : ℝ) ≤ 1 / (N + 1 : ℝ) := fun _ _ => by positivity
  have h1 : ∑ _i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    field_simp
  have iso : Isometry fun x : K => f x := Isometry.of_dist_eq fun x y => hf x x.2 y y.2
  have e₁ := kMembershipRangeGt _ _ (fun i => (⟨u i, hu i⟩ : K)) h0 h1 isometry_subtype_coe
  have e₂ := kMembershipRangeGt _ _ (fun i => (⟨u i, hu i⟩ : K)) h0 h1 iso
  rw [grpOver, grpOver, ← e₂, e₁]

structure CharZeroCondition_2 (P : Set X) (x : X) (φ : X → ℝ) : Prop where
  mem : x ∈ P
  lowIdentity : ∀ z ∈ P, conePairing z x = φ z
  topInProof : ∃ x' ∈ P, ∀ z ∈ P, conePairing z x' = -φ z

namespace CharZeroCondition_2
theorem lamEqFinrankIdentity (h : CharZeroCondition_2 P x φ) : ∃ x', x ⊞₂ x' = 0 ∧ ∀ z ∈ P, RadialMetricAction.IdealIndRenameBindData x x' z := by
  obtain ⟨x', hx', e⟩ := h.topInProof
  have cross : conePairing x x' = -radius x ^ 2 := by rw [e x h.mem, ← h.lowIdentity x h.mem, matrixEqPow]
  have sq : radius x' ^ 2 = radius x ^ 2 := by
    rw [← matrixEqPow, e x' hx', ← h.lowIdentity x' hx', matrixIdentity, cross, neg_neg]
  exact ⟨x', valueEqZero_68 ((sq_eq_sq₀ (valueNonneg _) (valueNonneg _)).1 sq) cross.le,
    fun z hz => by rw [RadialMetricAction.IdealIndRenameBindData, h.lowIdentity z hz, e z hz, add_neg_cancel]⟩

omit [IsCompleteCAT0 X] in
theorem matrixGt_52 {n n' : X} (hn : n ∈ P) (hn' : n' ∈ P) (h : ∀ z ∈ P, RadialMetricAction.IdealIndRenameBindData n n' z) :
    CharZeroCondition_2 P n fun z => conePairing z n :=
  ⟨hn, fun _ _ => rfl, n', hn', fun z hz => eq_neg_of_add_eq_zero_right (h z hz)⟩

omit [IsCompleteCAT0 X] in
theorem matrixGt_55 {n n' : X} (hn : n ∈ P) (hn' : n' ∈ P) (h : ∀ z ∈ P, RadialMetricAction.IdealIndRenameBindData n n' z) :
    CharZeroCondition_2 P n' fun z => -conePairing z n :=
  ⟨hn', fun z hz => eq_neg_of_add_eq_zero_right (h z hz), n, hn, fun _ _ => (neg_neg _).symm⟩

omit [IsCompleteCAT0 X] in
theorem congr (h : CharZeroCondition_2 P x φ) (e : ∀ z ∈ P, φ z = ψ z) : CharZeroCondition_2 P x ψ :=
  ⟨h.mem, fun z hz => (h.lowIdentity z hz).trans (e z hz),
    h.topInProof.imp fun _ hx' => ⟨hx'.1, fun z hz => by rw [hx'.2 z hz, e z hz]⟩⟩

omit [IsCompleteCAT0 X] in
theorem isomorphicImpl (h : CharZeroCondition_2 P x φ) (h' : CharZeroCondition_2 P y ψ) (e : ∀ z ∈ P, φ z = ψ z) : x = y :=
  xEqY_60 h.mem h'.mem fun z hz => by rw [h.lowIdentity z hz, h'.lowIdentity z hz, e z hz]

theorem matrixBound (h : CharZeroCondition_2 P x φ) (hu : u ∈ P) (hz : z ∈ P) : conePairing z (u ⊞₂ x) = conePairing z u + conePairing z x :=
  let ⟨_, o, k⟩ := h.lamEqFinrankIdentity
  RadialMetricAction.IdealIndRenameBindData.matrixBound o (k u hu) (k z hz)

theorem elimInProof (h : CharZeroCondition_2 P x φ) (hu : u ∈ P) (hu' : u' ∈ P) : u ⊞₂ u' ⊞₂ x = u ⊞₂ (u' ⊞₂ x) :=
  let ⟨_, o, k⟩ := h.lamEqFinrankIdentity
  RadialMetricAction.IdealIndRenameBindData.elimInProof o (k u hu) (k u' hu')

theorem grpOverIdentity_13 (h : CharZeroCondition_2 P x φ) {v : ℕ → X} (hvImpl : ∀ i, v i ∈ P) (N : ℕ) :
    grpOver v N ⊞₂ x = grpOver (fun i => v i ⊞₂ x) N :=
  let ⟨_, o, k⟩ := h.lamEqFinrankIdentity
  grpOverIdentity_6 (f := (· ⊞₂ x)) (isClosedProjIdentity o) (fun _ ha _ hb => RadialMetricAction.IdealIndRenameBindData.distBound o ha hb) (fun i => k _ (hvImpl i)) N

variable (hP : SmulBoxSpanDisjointUnionRightData P)
include hP
theorem aevalIff : CharZeroCondition_2 P 0 fun _ => 0 :=
  ⟨hP.zero, fun z _ => matrixEqZero z, 0, hP.zero, fun z _ => by rw [matrixEqZero, neg_zero]⟩

theorem smul (h : CharZeroCondition_2 P x φ) (c : ℝ≥0) : CharZeroCondition_2 P (c • x) fun z => c * φ z := by
  obtain ⟨x', hx', e⟩ := h.topInProof
  exact ⟨hP.smul c x h.mem, fun z hz => by rw [matrixIdentity_2, h.lowIdentity z hz], c • x', hP.smul c x' hx',
    fun z hz => by rw [matrixIdentity_2, e z hz, mul_neg]⟩

theorem box (h : CharZeroCondition_2 P x φ) (h' : CharZeroCondition_2 P y ψ) : CharZeroCondition_2 P (x ⊞₂ y) fun z => φ z + ψ z := by
  obtain ⟨x', hx', e⟩ := h.topInProof
  obtain ⟨y', hy', e'⟩ := h'.topInProof
  have nBound_8 : CharZeroCondition_2 P y' fun z => -ψ z :=
    ⟨hy', e', y, h'.mem, fun z hz => by rw [h'.lowIdentity z hz, neg_neg]⟩
  exact ⟨hP.box x h.mem y h'.mem, fun z hz => by rw [h'.matrixBound h.mem hz, h.lowIdentity z hz, h'.lowIdentity z hz],
    x' ⊞₂ y', hP.box x' hx' y' hy', fun z hz => by rw [nBound_8.matrixBound hx' hz, e z hz, e' z hz, neg_add]⟩

theorem spanInProof {σ : Type} {s : Finset σ} {v : σ → X} {χ : σ → X → ℝ} (h : ∀ i ∈ s, CharZeroCondition_2 P (v i) (χ i)) :
    CharZeroCondition_2 P (boxSum s v) fun z => ∑ i ∈ s, χ i z :=
  (spanMembership_4 (r := CharZeroCondition_2 P) (aevalIff hP) (fun _ _ _ _ => box hP) h).congr fun z _ => Finset.sum_apply z s χ

theorem subMembership {n n' : X} (hn : n ∈ P) (hn' : n' ∈ P) (h : ∀ z ∈ P, RadialMetricAction.IdealIndRenameBindData n n' z) (α : ℝ) :
    CharZeroCondition_2 P (subMembership n n' α) fun z => α * conePairing z n := by
  refine (((matrixGt_52 hn hn' h).smul hP _).box hP ((matrixGt_55 hn hn' h).smul hP _)).congr fun z _ => ?_
  rw [Real.coe_toNNReal', Real.coe_toNNReal', mul_neg, ← sub_eq_add_neg, ← sub_mul, max_zero_sub_max_neg_zero_eq_self]

theorem shiftElimEq (h : CharZeroCondition_2 P x φ) (h' : CharZeroCondition_2 P y ψ) (hu : u ∈ P) (hu' : u' ∈ P) :
    (u ⊞₂ x) ⊞₂ (u' ⊞₂ y) = (u ⊞₂ u') ⊞₂ (x ⊞₂ y) := by
  rw [← h'.elimInProof (hP.box u hu x h.mem) hu', boxMidIdentityEq (u ⊞₂ x) u', ← h.elimInProof hu' hu, boxMidIdentityEq u' u,
    h'.elimInProof (hP.box u hu u' hu') h.mem]
end CharZeroCondition_2

end ArithmeticProofFramework.ResidueGeometry
