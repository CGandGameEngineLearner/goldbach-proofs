module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.ComapSubmodule
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.ScalarColumnImage2
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.Pattern

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.ProdConstOnePropextTheory
variable {A B A' B' P : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] [Fintype P] (F : Flat) (s G : ℝ)

private theorem mulEqInl_2 (t : mvPolynomialMatrix B) (u : mvPolynomialMatrix A) (t' : mvPolynomialMatrix B') (u' : mvPolynomialMatrix A') (k : B → A → ℚ) (k' : B' → A' → ℚ)
    (z) : (integralIdentityIdentity_2 s (t.mul t') (u.mul u') fun β α => k β.1 α.1 * k' β.2 α.2).T z =
      (∑ β, ∑ α, k β α * t.T β (fun l => z (.inl (.inl l))) * u.T α fun l => z (.inr (.inl l))) *
        ∑ β, ∑ α, k' β α * t'.T β (fun l => z (.inl (.inr l))) * u'.T α fun l => z (.inr (.inr l)) := by
  refine Eq.symm ((sum_mul_sum ..).trans ((Fintype.sum_prod_type' _).symm.trans (sum_congr rfl fun β _ => ?_)))
  refine (sum_mul_sum ..).trans ((Fintype.sum_prod_type' _).symm.trans (sum_congr rfl fun α _ => ?_))
  exact (mul_mul_mul_comm ..).trans (congrArg (· * _) (mul_mul_mul_comm ..))

private theorem inlIdentity_114 (t : mvPolynomialMatrix B) (u : mvPolynomialMatrix A) (t' : mvPolynomialMatrix B') (u' : mvPolynomialMatrix A') (K) (z) :
    (integralIdentityIdentity_2 s (t.mul t') (u.mul u') K).supportLeUniv z =
      (t.supportLeUniv (fun l => z (.inl (.inl l))) + u.supportLeUniv fun l => z (.inr (.inl l))) +
        (t'.supportLeUniv (fun l => z (.inl (.inr l))) + u'.supportLeUniv fun l => z (.inr (.inr l))) :=
  (inlIdentity_5 ..).trans ((congrArg₂ (· + ·) (mvPolynomialMatrix.inlIdentity_4 ..) (mvPolynomialMatrix.inlIdentity_4 ..)).trans (add_add_add_comm ..))

private theorem inlIdentity_102 (t : mvPolynomialMatrix B) (u : mvPolynomialMatrix A) (t' : mvPolynomialMatrix B') (u' : mvPolynomialMatrix A') (k k') (z) :
    ((integralIdentityIdentity_2 s t u k).mul (integralIdentityIdentity_2 s t' u' k')).supportLeUniv z =
      (t.supportLeUniv (fun l => z (.inl (.inl l))) + u.supportLeUniv fun l => z (.inl (.inr l))) +
        (t'.supportLeUniv (fun l => z (.inr (.inl l))) + u'.supportLeUniv fun l => z (.inr (.inr l))) :=
  (IteNeRightIffFlatTheory.inlIdentity_4 ..).trans (congrArg₂ (· + ·) (inlIdentity_5 ..) (inlIdentity_5 ..))

theorem mulIdentity_289 (t : mvPolynomialMatrix B) (u : mvPolynomialMatrix A) (t' : mvPolynomialMatrix B') (u' : mvPolynomialMatrix A') (k : B → A → ℚ) (k' : B' → A' → ℚ) :
    (integralIdentityIdentity_2 s (t.mul t') (u.mul u') fun β α => k β.1 α.1 * k' β.2 α.2).ex F G =
      (integralIdentityIdentity_2 s t u k).ex F G * (integralIdentityIdentity_2 s t' u' k').ex F G := by
  rw [← kroneckerMapTraceEnd.mulIdentity_46]
  refine kroneckerMapTraceEnd.notNotIteTrueEq F G ?_ ?_
  · refine kroneckerMapTraceEnd.ZXCondition.locComapSubmodule (Sum.elim (Sum.map .inl .inl) (Sum.map .inr .inr)) ?_ (fun _ _ => 1)
      (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr (.inl _) => id | .inr (.inr _) => id)
      (fun z => ?_) fun z _ => ?_
    · rintro ((l | l) | (l | l)) <;> rfl
    · rw [prod_const_one, one_mul]
      exact mulEqInl_2 s t u t' u' k k' z
    · rw [inlIdentity_114, inlIdentity_102]
      rfl
  · refine kroneckerMapTraceEnd.ZXCondition.locComapSubmodule (Sum.elim (Sum.map .inl .inl) (Sum.map .inr .inr)) ?_ (fun _ _ => 1)
      (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr (.inl _) => id | .inr (.inr _) => id)
      (fun z => ?_) fun z _ => ?_
    · rintro ((l | l) | (l | l)) <;> rfl
    · rw [prod_const_one, one_mul]
      exact Eq.symm ((mulEqInl_2 ..).trans rfl)
    · rw [inlIdentity_114, inlIdentity_102]
      rfl

theorem expIdentity_49 [Nonempty A] [Nonempty B] : Real.exp (-(s * Real.log (Fintype.card (A × B))) / G) =
    Real.exp (-(s * Real.log (Fintype.card A)) / G) * Real.exp (-(s * Real.log (Fintype.card B)) / G) := by
  rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
    (Nat.cast_ne_zero.2 Fintype.card_ne_zero), mul_add, neg_add, add_div, Real.exp_add]

theorem valueEqZero_690 [IsEmpty A] (t u : mvPolynomialMatrix A) : (evalEqZero s t u).ex F G = 0 :=
  kroneckerMapTraceEnd.valueEqZero_84 F G (funext fun _ => Fintype.sum_empty _)

theorem withLpIdentity (t u : mvPolynomialMatrix A) :
    evalEqZero s t u = (integralIdentityIdentity_2 s t u fun β α => aevalIdentity_3 (β = α)).up (-(s * Real.log (Fintype.card A))) := rfl

theorem adjoinIdentityEqAevalIdentity {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → mvPolynomialMatrix A) (a : ι → mvPolynomialMatrix A) (m : Matrix κ ι ℚ) :
    adjoinIdentity s b a m = (integralIdentityIdentity_2 s (mvPolynomialMatrix.detEqFromCols b) (mvPolynomialMatrix.detEqFromCols a) fun β α => aevalIdentity_3 (β.2 = α.2) * m β.1 α.1).up
      (-(s * Real.log (Fintype.card A))) :=
  congrArg (fun k => (integralIdentityIdentity_2 s (mvPolynomialMatrix.detEqFromCols b) (mvPolynomialMatrix.detEqFromCols a) k).up _) (funext₂ fun _ _ => aevalIdentityIdentity_5 _)

theorem mulIdentity_69 (t u : mvPolynomialMatrix A) (t' u' : mvPolynomialMatrix B) :
    (evalEqZero s (t.mul t') (u.mul u')).ex F G = (evalEqZero s t u).ex F G * (evalEqZero s t' u').ex F G := by
  rcases isEmpty_or_nonempty A with hA | hA
  · rw [valueEqZero_690, valueEqZero_690, zero_mul]
  rcases isEmpty_or_nonempty B with hB | hB
  · rw [valueEqZero_690, valueEqZero_690 F s G t', mul_zero]
  simp only [withLpIdentity, kroneckerMapTraceEnd.expIdentity_8, expIdentity_49, Prod.ext_iff, aevalIdentityIdentity_4]
  rw [mulIdentity_289 F s G t u t' u' (fun β α => aevalIdentity_3 (β = α)) fun β α => aevalIdentity_3 (β = α), mul_mul_mul_comm]

theorem productSubmodulesEqProd_2 (Y : P → kroneckerMapTraceEnd) : (IteNeRightIffFlatTheory.productSubmodules Y).ex F G = ∏ p, (Y p).ex F G := by
  by_cases h : ∀ p, (Y p).T ≠ 0
  · simp only [kroneckerMapTraceEnd.expIdentity_20 F G (IteNeRightIffFlatTheory.productSubmodulesNeZero h), kroneckerMapTraceEnd.expIdentity_20 F G (h _), IteNeRightIffFlatTheory.productSubmodulesEqSum_2 F Y h, sum_div,
      Real.exp_sum]
  · obtain ⟨p, hp⟩ := not_forall.1 h
    rw [prod_eq_zero (mem_univ p) (kroneckerMapTraceEnd.valueEqZero_84 F G (not_not.1 hp))]
    exact kroneckerMapTraceEnd.valueEqZero_84 F G (funext fun z => prod_eq_zero (mem_univ p) (congrFun (not_not.1 hp) _))

variable [DecidableEq P] {𝒜 ℬ : P → Type} [∀ p, Fintype (𝒜 p)] [∀ p, Fintype (ℬ p)]
  (t : ∀ p, mvPolynomialMatrix (ℬ p)) (u : ∀ p, mvPolynomialMatrix (𝒜 p)) (k : ∀ p, ℬ p → 𝒜 p → ℚ)

private theorem productSubmodulesEqInl (z) : (integralIdentityIdentity_2 s (mvPolynomialMatrix.productSubmodules t) (mvPolynomialMatrix.productSubmodules u) fun β α => ∏ p, k p (β p) (α p)).T z =
    ∏ p, ∑ β, ∑ α, k p β α * (t p).T β (fun l => z (.inl ⟨p, l⟩)) * (u p).T α fun l => z (.inr ⟨p, l⟩) := by
  refine Eq.symm ((Fintype.prod_sum _).trans (sum_congr rfl fun β _ => (Fintype.prod_sum _).trans
    (sum_congr rfl fun α _ => ?_)))
  exact prod_mul_distrib.trans (congrArg (· * _) prod_mul_distrib)

private theorem productSubmodulesEqInl_3 (K) (z) : (integralIdentityIdentity_2 s (mvPolynomialMatrix.productSubmodules t) (mvPolynomialMatrix.productSubmodules u) K).supportLeUniv z =
    ∑ p, ((t p).supportLeUniv (fun l => z (.inl ⟨p, l⟩)) + (u p).supportLeUniv fun l => z (.inr ⟨p, l⟩)) :=
  (inlIdentity_5 ..).trans ((congrArg₂ (· + ·) (mvPolynomialMatrix.productSubmodulesEqSum ..) (mvPolynomialMatrix.productSubmodulesEqSum ..)).trans sum_add_distrib.symm)

omit [DecidableEq P] in
private theorem productSubmodulesEqInl_2 (z) : (IteNeRightIffFlatTheory.productSubmodules fun p => integralIdentityIdentity_2 s (t p) (u p) (k p)).supportLeUniv z =
    ∑ p, ((t p).supportLeUniv (fun l => z ⟨p, .inl l⟩) + (u p).supportLeUniv fun l => z ⟨p, .inr l⟩) :=
  (IteNeRightIffFlatTheory.productSubmodulesEqSum ..).trans (sum_congr rfl fun _ _ => inlIdentity_5 ..)

theorem productSubmodulesEqProd_3 : (integralIdentityIdentity_2 s (mvPolynomialMatrix.productSubmodules t) (mvPolynomialMatrix.productSubmodules u) fun β α => ∏ p, k p (β p) (α p)).ex F G =
    ∏ p, (integralIdentityIdentity_2 s (t p) (u p) (k p)).ex F G := by
  rw [← productSubmodulesEqProd_2]
  refine kroneckerMapTraceEnd.notNotIteTrueEq F G ?_ ?_
  · refine kroneckerMapTraceEnd.ZXCondition.locComapSubmodule (fun | ⟨p, .inl l⟩ => .inl ⟨p, l⟩ | ⟨p, .inr l⟩ => .inr ⟨p, l⟩) ?_ (fun _ _ => 1)
      (fun | ⟨_, .inl _⟩ => id | ⟨_, .inr _⟩ => id) (fun z => ?_) fun z _ => ?_
    · rintro ⟨p, l | l⟩ <;> rfl
    · rw [prod_const_one, one_mul]
      exact productSubmodulesEqInl s t u k z
    · rw [productSubmodulesEqInl_3, productSubmodulesEqInl_2]
      rfl
  · refine kroneckerMapTraceEnd.ZXCondition.locComapSubmodule (fun | .inl ⟨p, l⟩ => ⟨p, .inl l⟩ | .inr ⟨p, l⟩ => ⟨p, .inr l⟩) ?_ (fun _ _ => 1)
      (fun | .inl ⟨_, _⟩ => id | .inr ⟨_, _⟩ => id) (fun z => ?_) fun z _ => ?_
    · rintro (l | l) <;> rfl
    · rw [prod_const_one, one_mul]
      exact Eq.symm ((productSubmodulesEqInl ..).trans rfl)
    · rw [productSubmodulesEqInl_3, productSubmodulesEqInl_2]
      rfl

theorem expIdentity_56 (h : ∀ p, Nonempty (𝒜 p)) : Real.exp (-(s * Real.log (Fintype.card (∀ p, 𝒜 p))) / G) =
    ∏ p, Real.exp (-(s * Real.log (Fintype.card (𝒜 p))) / G) := by
  rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod fun _ _ => Nat.cast_ne_zero.2 Fintype.card_ne_zero, mul_sum,
    ← sum_neg_distrib, sum_div, Real.exp_sum]

theorem productSubmodulesEqProd (t u : ∀ p, mvPolynomialMatrix (𝒜 p)) :
    (evalEqZero s (mvPolynomialMatrix.productSubmodules t) (mvPolynomialMatrix.productSubmodules u)).ex F G = ∏ p, (evalEqZero s (t p) (u p)).ex F G := by
  by_cases h : ∀ p, Nonempty (𝒜 p)
  · simp only [withLpIdentity, kroneckerMapTraceEnd.expIdentity_8, expIdentity_56 s G h, funext_iff, aevalIdentityIdentity_16, prod_mul_distrib]
    rw [productSubmodulesEqProd_3 F s G t u fun _ β α => aevalIdentity_3 (β = α)]
  · obtain ⟨p, hp⟩ := not_forall.1 h
    have := not_nonempty_iff.1 hp
    have : IsEmpty (∀ p, 𝒜 p) := ⟨fun ω => this.elim (ω p)⟩
    rw [valueEqZero_690, prod_eq_zero (mem_univ p) (valueEqZero_690 ..)]

end ArithmeticProofFramework.FlatRealization.ProdConstOnePropextTheory
