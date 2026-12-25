module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.ProductSubmodulesComapSubmodule

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.ProdConstOnePropextTheory
open mvPolynomialMatrix
variable {A B A' B' ι κ ι' κ' : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] [Fintype ι] [Fintype κ]
  [Fintype ι'] [Fintype κ'] (F : Flat) {s G R : ℝ}

theorem comapSubmoduleIdentity_59 (t : mvPolynomialMatrix B) (u : mvPolynomialMatrix A) (φ : B' ≃ B) (ψ : A' ≃ A) (k : B → A → ℚ) :
    (integralIdentityIdentity_2 s (t.comapSubmodule φ) (u.comapSubmodule ψ) fun β α => k (φ β) (ψ α)) = integralIdentityIdentity_2 s t u k :=
  comapSubmoduleIdentity_10 s t u φ ψ fun _ => Fintype.sum_equiv φ _ _ fun _ => Fintype.sum_equiv ψ _ _ fun _ => rfl

section mul
variable (b : κ → mvPolynomialMatrix A) (a : ι → mvPolynomialMatrix A) (m : Matrix κ ι ℚ) (b' : κ' → mvPolynomialMatrix B) (a' : ι' → mvPolynomialMatrix B)
  (m' : Matrix κ' ι' ℚ)

private theorem adjoinIdentityEqExp_5 [Nonempty A] [Nonempty B] : (adjoinIdentity s b a m).ex F G * (adjoinIdentity s b' a' m').ex F G =
    Real.exp (-(s * Real.log (Fintype.card (A × B))) / G) * (integralIdentityIdentity_2 s (comapSubmodule_7 b b') (comapSubmodule_7 a a')
      fun β α => aevalIdentity_3 (β.2 = α.2) * Matrix.kroneckerMap (· * ·) m m' β.1 α.1).ex F G := by
  rw [adjoinIdentityEqAevalIdentity, adjoinIdentityEqAevalIdentity, kroneckerMapTraceEnd.expIdentity_8, kroneckerMapTraceEnd.expIdentity_8, mul_mul_mul_comm, expIdentity_49, ← mulIdentity_289,
    ← comapSubmoduleIdentity_59 _ _ (Equiv.prodProdProdComm κ κ' A B) (Equiv.prodProdProdComm ι ι' A B)]
  refine congrArg (fun k => _ * (integralIdentityIdentity_2 s (comapSubmodule_7 b b') (comapSubmodule_7 a a') k).ex F G) (funext₂ fun β α => ?_)
  rw [Prod.ext_iff, aevalIdentityIdentity_4]
  exact mul_mul_mul_comm ..

theorem adjoinIdentityBound [Nonempty A] [Nonempty B] (hG : 0 < G) :
    (adjoinIdentity s b a m).ex F G * (adjoinIdentity s b' a' m').ex F G ≤
      (adjoinIdentity s (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
        (Matrix.kroneckerMap (· * ·) m m')).ex F G := by
  rw [adjoinIdentityEqExp_5, adjoinIdentityEqAevalIdentity, kroneckerMapTraceEnd.expIdentity_8]
  exact mul_le_mul_of_nonneg_left ((shiftUncurry (comapSubmoduleGt_2 b b') (comapSubmoduleGt_2 a a') _).evalDistinct.sumLeCard F hG)
    (Real.exp_pos _).le

private theorem expBound_129 {C : Type} [Fintype C] (t : mvPolynomialMatrix C) (k : C → (ι × ι') × A × B → ℚ) (hR : 0 ≤ R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (ha' : ∀ i l, ‖(a' i).d l‖ ≤ R) (hG : 0 < G) :
    (integralIdentityIdentity_2 s t (detEqFromCols fun p : ι × ι' => (a p.1).mul (a' p.2)) k).ex F G ≤
      (integralIdentityIdentity_2 s t (comapSubmodule_7 a a') k).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card (ι × ι')) / G) := by
  refine ((shiftUncurry (Loc.reflImpl t) (locGt_5 a a') k).evalDistinct.sumLeCard F hG).trans
    ((labBound_2 F s t _ _ _ (comapSubmodule_7 a a').d (q₀ := .inl none) rfl k hR ?_ hG).trans (mul_le_mul_of_nonneg_right
      ((shiftUncurry (Loc.reflImpl t) (comapSubmoduleGtLoc a a') k).evalDistinct.sumLeCard F hG) (Real.exp_pos _).le))
  rintro (l | l)
  exacts [normLeR_3 hR ha l, normLeR_3 hR ha' l]

theorem adjoinIdentityBound_4 [Nonempty A] [Nonempty B] (hG : 0 < G) (hR : 0 ≤ R) (hb : ∀ k l, ‖(b k).d l‖ ≤ R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hb' : ∀ k l, ‖(b' k).d l‖ ≤ R) (ha' : ∀ i l, ‖(a' i).d l‖ ≤ R) :
    (adjoinIdentity s (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
        (Matrix.kroneckerMap (· * ·) m m')).ex F G ≤
      (adjoinIdentity s b a m).ex F G * (adjoinIdentity s b' a' m').ex F G * Real.exp (Real.pi * R *
        (Real.log (Fintype.card (ι × ι')) + Real.log (Fintype.card (κ × κ'))) / G) := by
  rw [adjoinIdentityEqExp_5, adjoinIdentityEqAevalIdentity, kroneckerMapTraceEnd.expIdentity_8, mul_assoc, mul_add, add_comm, add_div, Real.exp_add, ← mul_assoc (kroneckerMapTraceEnd.ex ..)]
  refine mul_le_mul_of_nonneg_left ((expBound_129 F a a' _ _ hR ha ha' hG).trans
    (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)) (Real.exp_pos _).le
  rw [addZeroFinCasesGt, addZeroFinCasesGt F G s (comapSubmodule_7 b b')]
  exact expBound_129 F b b' _ _ hR hb hb' hG
end mul

theorem productSubmodulesGt_5 {P : Type} [Fintype P] [DecidableEq P] (hG : 0 < G) (b : κ → mvPolynomialMatrix A)
    (a : ι → mvPolynomialMatrix A) (m : Matrix κ ι ℚ) : (adjoinIdentity s b a m).ex F G ^ Fintype.card P ≤
      (adjoinIdentity s (fun g : P → κ => mvPolynomialMatrix.productSubmodules fun p => b (g p)) (fun f : P → ι => mvPolynomialMatrix.productSubmodules fun p => a (f p))
        (Matrix.of fun g f => ∏ p, m (g p) (f p))).ex F G := by
  by_cases hA : ¬∀ _ : P, Nonempty A
  · obtain ⟨p, hp⟩ := not_forall.1 hA
    have := not_nonempty_iff.1 hp
    rw [kroneckerMapTraceEnd.valueEqZero_84 F G (funext fun _ => Fintype.sum_empty _), zero_pow (Fintype.card_pos_iff.2 ⟨p⟩).ne']
    exact kroneckerMapTraceEnd.valueNonneg_16 ..
  rw [← card_univ, ← prod_const, adjoinIdentityEqAevalIdentity, adjoinIdentityEqAevalIdentity, kroneckerMapTraceEnd.expIdentity_8, kroneckerMapTraceEnd.expIdentity_8, prod_mul_distrib,
    expIdentity_56 s G (not_not.1 hA), ← productSubmodulesEqProd_3,
    ← comapSubmoduleIdentity_59 _ _ (Equiv.arrowProdEquivProdArrow P (fun _ => κ) fun _ => A).symm
      (Equiv.arrowProdEquivProdArrow P (fun _ => ι) fun _ => A).symm]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_)
    ((shiftUncurry (productSubmodulesGt_3 b) (productSubmodulesGt_3 a) _).evalDistinct.sumLeCard F hG)) (prod_nonneg fun _ _ => (Real.exp_pos _).le)
  refine congrArg (fun k => (integralIdentityIdentity_2 s (productSubmodulesComapSubmodule b P) (productSubmodulesComapSubmodule a P) k).ex F G) (funext₂ fun β α => ?_)
  rw [funext_iff, aevalIdentityIdentity_16]
  exact prod_mul_distrib

theorem productSubmodulesGt {P : Type} [Fintype P] [DecidableEq P] (hG : 0 < G) (t : mvPolynomialMatrix A) (a : ι → mvPolynomialMatrix A) :
    (adjoinIdentity s (fun _ : Unit => t) a fun _ _ => 1).ex F G ^ Fintype.card P ≤
      (adjoinIdentity s (fun _ : Unit => mvPolynomialMatrix.productSubmodules fun _ : P => t) (fun f : P → ι => mvPolynomialMatrix.productSubmodules fun p => a (f p))
        fun _ _ => 1).ex F G := by
  refine (productSubmodulesGt_5 F hG _ a _).trans_eq ?_
  rw [← adjoinIdentityIdentity_2 F _ _ _ (Equiv.refl (P → ι)) (Equiv.ofUnique Unit (P → Unit))]
  exact congrArg (fun m => (adjoinIdentity s _ _ m).ex F G) (Matrix.ext fun _ _ => prod_const_one)

end ArithmeticProofFramework.FlatRealization.ProdConstOnePropextTheory
