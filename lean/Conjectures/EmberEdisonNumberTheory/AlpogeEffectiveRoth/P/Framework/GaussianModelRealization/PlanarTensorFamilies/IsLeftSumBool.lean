module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.Isomorphic

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.BlankFlatTheory
open Flat (Vleft)

def aevalMembership (L : Type) [DecidableEq L] : Finset (weierstrassCurveSubmodule L) := {.o, .z}

theorem aevalMembershipMembership {L : Type} [DecidableEq L] : weierstrassCurveSubmodule.o ∈ aevalMembership L := by simp [aevalMembership]

theorem PostCarrier_2.hLeVleft (H : PostCarrier_2) {h : ℝ} (hh : 0 ≤ h) (s : ℝ) : h ≤ Vleft fun v : aevalMembership H.L => H.surjectiveIffValuation h s v :=
  (distEqT hh).ge.trans (distLeVleft (fun v : aevalMembership H.L => H.surjectiveIffValuation h s v) ⟨.o, aevalMembershipMembership⟩ ⟨.z, by simp [aevalMembership]⟩)

theorem PostCarrier_2.vleftLeAdd_2 (H : PostCarrier_2) {h s R : ℝ} (hh : 0 ≤ h) (hs : h ≤ s) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) :
    Vleft (H.surjectiveIffValuation h s) ≤ s + Real.pi * R := by
  refine vleftLeAdd _ (hh.trans hs) hR ?_
  rintro (_ | _ | _ | l)
  exacts [.inl (norm_zero.trans_le hR), .inr ⟨h, ⟨hh, hs⟩, rfl⟩, .inr ⟨s, ⟨hh.trans hs, le_rfl⟩, rfl⟩, .inl (hd l)]

namespace subringInProof_5
variable {H : PostCarrier_2} {K : Type} [Fintype K] {A B C : subringInProof_5 H K} (F : Flat) {h s G : ℝ}

abbrev ex (A : subringInProof_5 H K) (F : Flat) (h s G : ℝ) : ℝ := (A.recZMod h s).ex F G

theorem MeasureSubgroupEquivCondition.sumLeCard (hr : A.MeasureSubgroupEquivCondition B) (hG : 0 < G) : A.ex F h s G ≤ B.ex F h s G := (hr.evalDistinct h s).sumLeCard F hG

open Classical in
@[reducible] def aevalEqRange (A : subringInProof_5 H K) (p : A.O → A.Z → Prop) : subringInProof_5 H K :=
  { A with T := fun a b k x => if p a b then A.T a b k x else 0 }

theorem addBound_166 (A : subringInProof_5 H K) (α : A.O → ℕ) (β : A.Z → ℕ) (e : ℕ) (he : ∀ a b k x, A.T a b k x ≠ 0 → e ≤ α a + β b)
    (hG : 0 < G) : (A.aevalEqRange fun a b => α a + β b = e).ex F h s G ≤ A.ex F h s G := by
  let g : ∀ v, (A.recZMod h s).X v → ℕ := weierstrassCurveSubmodule.rec α β (fun _ => 0) fun _ _ => 0
  have hg : ∀ x : ∀ v, (A.recZMod h s).X v, ∑ v, g v (x v) = α (x .o) + β (x .z) := fun x => by
    rw [weierstrassCurveSubmodule.sum_eq]
    simp [g]
  have := (sumIdentity_103 (A.recZMod h s) g e fun x hx => hg x ▸ he _ _ _ _ hx).sumLeCard F hG
  simp only [hg] at this
  convert this using 1
  refine congrArg (fun T => ((A.recZMod h s).evalIffShift T).ex F G) (funext fun x => ?_)
  exact ite_congr rfl (fun _ => rfl) fun _ => rfl

def lab (A B : subringInProof_5 H K) (h s : ℝ) : ∀ v, ((A ⊞ B).recZMod h s).X v → Bool :=
  weierstrassCurveSubmodule.rec Sum.isLeft Sum.isLeft (fun _ => true) fun _ _ => true

theorem recZModAevalMembership (A B : subringInProof_5 H K) (h s : ℝ) : ((A ⊞ B).recZMod h s).ExpMulCondition_2 (aevalMembership H.L) (lab A B h s) := by
  intro x hx
  obtain ⟨a, b, k, x, rfl⟩ := weierstrassCurveSubmodule.pointsNeMvPolynomial x
  have hab : a.isLeft = b.isLeft := by
    rcases a with a | a <;> rcases b with b | b <;> first | rfl | exact absurd rfl hx
  intro u hu v hvImpl
  simp only [aevalMembership, mem_insert, mem_singleton] at hu hvImpl
  rcases hu with rfl | rfl <;> rcases hvImpl with rfl | rfl
  exacts [rfl, hab, hab.symm, rfl]

omit [Fintype K] in
theorem isLeftIdentity_6 (A B : subringInProof_5 H K) : A.MeasureSubgroupEquivCondition ((A ⊞ B).aevalEqRange fun a _ => a.isLeft = true) :=
  .iteMulIteNeRightIff .inl .inl (fun _ _ => by funext k x; simp) fun _ => le_rfl

omit [Fintype K] in
theorem isLeftIdentity_5 (A B : subringInProof_5 H K) : B.MeasureSubgroupEquivCondition ((A ⊞ B).aevalEqRange fun a _ => a.isLeft = false) :=
  .iteMulIteNeRightIff .inr .inr (fun _ _ => by funext k x; simp) fun _ => le_rfl

omit [Fintype K] in
theorem isLeftIdentity_4 (A B : subringInProof_5 H K) : ((A ⊞ B).aevalEqRange fun a _ => a.isLeft = true).MeasureSubgroupEquivCondition A := by
  classical
  refine ⟨Sum.elim (fun a a' => if a' = a then 1 else 0) 0, Sum.elim (fun b b' => if b' = b then 1 else 0) 0, ?_, ?_⟩
  · rintro (a | a) (b | b) k x <;> simp
  · rintro (a | a) a' h
    · rw [(ite_ne_right_iff.1 h).1]
      exact le_rfl
    · exact absurd rfl h

omit [Fintype K] in
theorem isLeftIdentity_3 (A B : subringInProof_5 H K) : ((A ⊞ B).aevalEqRange fun a _ => a.isLeft = false).MeasureSubgroupEquivCondition B := by
  classical
  refine ⟨Sum.elim 0 fun a a' => if a' = a then 1 else 0, Sum.elim 0 fun b b' => if b' = b then 1 else 0, ?_, ?_⟩
  · rintro (a | a) (b | b) k x <;> simp
  · rintro (a | a) a' h
    · exact absurd rfl h
    · rw [(ite_ne_right_iff.1 h).1]
      exact le_rfl

theorem addBound_182 (A B : subringInProof_5 H K) (hG : 0 < G) (hV : Vleft (H.surjectiveIffValuation h s) ≤ G) :
    (A ⊞ B).ex F h s G ≤ A.ex F h s G + B.ex F h s G := by
  let T : Bool → (∀ v, ((A ⊞ B).recZMod h s).X v) → ℚ := fun c =>
    (((A ⊞ B).aevalEqRange fun a _ => a.isLeft = c).recZMod h s).T
  have hT : ∑ c, T c = ((A ⊞ B).recZMod h s).T := by
    funext x
    rw [Fintype.sum_bool]
    cases hx : (x .o).isLeft <;> simp [T, hx]
  have := kroneckerMapTraceEnd.hasSumGtFactorial F ((A ⊞ B).recZMod h s) T hG hV
  rw [hT, Fintype.sum_bool] at this
  exact this.trans (add_le_add ((isLeftIdentity_4 A B).sumLeCard F hG) ((isLeftIdentity_3 A B).sumLeCard F hG))

theorem addBound_160 (A B : subringInProof_5 H K) (hG : 0 < G) (hh : G ≤ h) :
    A.ex F h s G + B.ex F h s G ≤ (A ⊞ B).ex F h s G := by
  have := kroneckerMapTraceEnd.sumBound_33 F ((A ⊞ B).recZMod h s) (aevalMembership H.L) (lab A B h s) (recZModAevalMembership A B h s) aevalMembershipMembership hG
    (hh.trans (H.hLeVleft (hG.le.trans hh) s))
  rw [Fintype.sum_bool] at this
  exact (add_le_add ((isLeftIdentity_6 A B).sumLeCard F hG) ((isLeftIdentity_5 A B).sumLeCard F hG)).trans this

def Le (F : Flat) (h s G c : ℝ) (A B : subringInProof_5 H K) : Prop := ∀ Z : subringInProof_5 H K, (A ⊞ Z).ex F h s G ≤ c * (B ⊞ Z).ex F h s G

variable {F} {c c' : ℝ}

theorem MeasureSubgroupEquivCondition.le (hr : A.MeasureSubgroupEquivCondition B) (hG : 0 < G) : Le F h s G 1 A B := fun Z => by
  rw [one_mul]
  exact (hr.elimSumSumType Z).sumLeCard F hG

theorem Le.trans (h₁ : Le F h s G c A B) (h₂ : Le F h s G c' B C) (hc : 0 ≤ c) : Le F h s G (c * c') A C := fun Z =>
  (h₁ Z).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h₂ Z) hc)

theorem Le.mulOneInProof_2 (h₁ : Le F h s G c A B) (h₂ : B.MeasureSubgroupEquivCondition C) (hc : 0 ≤ c) (hG : 0 < G) : Le F h s G c A C := by
  simpa only [mul_one] using h₁.trans (h₂.le hG) hc

theorem MeasureSubgroupEquivCondition.oneMulZeroLeOne (h₁ : A.MeasureSubgroupEquivCondition B) (h₂ : Le F h s G c B C) (hG : 0 < G) : Le F h s G c A C := by
  simpa only [one_mul] using (h₁.le hG).trans h₂ zero_le_one

theorem Le.elimSumSumType (h₁ : Le F h s G c A B) (C : subringInProof_5 H K) (hc : 0 ≤ c) (hG : 0 < G) :
    Le F h s G c (A ⊞ C) (B ⊞ C) := fun Z =>
  ((equivSumAssoc A C Z).sumLeCard F hG).trans ((h₁ _).trans (mul_le_mul_of_nonneg_left ((equivSumAssoc_2 B C Z).sumLeCard F hG) hc))

theorem Le.mulOneInProof (h₁ : Le F h s G c A B) (C : subringInProof_5 H K) (hc : 0 ≤ c) (hG : 0 < G) :
    Le F h s G c (C ⊞ A) (C ⊞ B) :=
  (swapLeRfl C A).oneMulZeroLeOne ((h₁.elimSumSumType C hc hG).mulOneInProof_2 (swapLeRfl B C) hc hG) hG

end subringInProof_5
end ArithmeticProofFramework.FlatRealization.BlankFlatTheory
