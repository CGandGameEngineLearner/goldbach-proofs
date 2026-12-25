module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.EquivPermRangeChainData
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.InlInrLog

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
open Flat (Vleft)
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

section subalgebraInProof_23
variable {A : Type} [Fintype A]

open Classical in
private theorem subalgebraIdentity_4 (T : (∀ v, X v) → ℚ) (a₀ : A) (z : ∀ p : V × A, X p.1) :
    subalgebraInProof_23 T A z = if ∀ v a, z (v, a) = z (v, a₀) then T fun v => z (v, a₀) else 0 := by
  rw [subalgebraInProof_23, sum_eq_single fun v => z (v, a₀)]
  · exact SetoidSubsetConvexHullTheory.hqEq Prod.forall
  · exact fun x _ hx => ite_eq_right fun hz => hx (funext fun v => (hz (v, a₀)).symm)
  · simp

private theorem subalgebraNeZero_2 [Nonempty A] {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) : subalgebraInProof_23 T A ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hT
  refine Function.ne_iff.2 ⟨fun p => x p.1, ?_⟩
  simpa [subalgebraIdentity_4 T (Classical.arbitrary A)] using hx

private theorem subalgebraIdentity_19 [Nonempty A] (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) :
    subalgebraInProof_23 (tensorKroneckerProduct S T) A = tensorKroneckerProduct (subalgebraInProof_23 S A) (subalgebraInProof_23 T A) := by
  funext z
  simp only [tensorKroneckerProduct, subalgebraIdentity_4 _ (Classical.arbitrary A), ite_zero_mul_ite_zero]
  exact SetoidSubsetConvexHullTheory.hqEq ⟨fun h => ⟨fun v a => congrArg Prod.fst (h v a), fun v a => congrArg Prod.snd (h v a)⟩,
    fun h v a => Prod.ext (h.1 v a) (h.2 v a)⟩

private theorem subalgebraIdentity_23 [Nonempty A] (n : ℕ) (T : (∀ v, X v) → ℚ) : subalgebraInProof_23 (tensorPower n T) A = tensorPower n (subalgebraInProof_23 T A) := by
  funext z
  simp only [tensorPower, subalgebraIdentity_4 _ (Classical.arbitrary A), prod_ite_zero]
  exact SetoidSubsetConvexHullTheory.hqEq ⟨fun h i _ v a => congrFun (h v a) i, fun h v a => funext fun i => h i (mem_univ i) v a⟩

end subalgebraInProof_23

theorem PolynomialVleftCondition.kroneckerMapEqTrace {G : Flat} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {y : V → EuclideanPlane} {c c' : ℝ} (hS : S ≠ 0)
    (hT : T ≠ 0) (h : PolynomialVleftCondition G S y c) (h' : PolynomialVleftCondition G T y c') : PolynomialVleftCondition G (tensorKroneckerProduct S T) y (c + c') := by
  intro A _ _ _ k
  rw [subalgebraIdentity_19, G.mul _ _ _ hS hT, G.mul _ _ _ (subalgebraNeZero_2 hS) (subalgebraNeZero_2 hT)]
  linarith [h A k, h' A k]

theorem PolynomialVleftCondition.finrankEqSubmodule {G : Flat} {T : (∀ v, X v) → ℚ} {y : V → EuclideanPlane} {c : ℝ} (hT : T ≠ 0) (h : PolynomialVleftCondition G T y c)
    (n : ℕ) : PolynomialVleftCondition G (tensorPower n T) y (n * c) := by
  have _ := hT
  intro A _ _ _ k
  rw [subalgebraIdentity_23, G.pow, G.pow]
  linarith [mul_le_mul_of_nonneg_left (h A k) n.cast_nonneg]

set_option maxHeartbeats 800000 in
theorem logCard_6 (G : Flat) {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] {S : Finset V}
    (hS : S.Nonempty) (y : V → EuclideanPlane) :
    PolynomialVleftCondition G (equalityTensor (A := M) S) y ((1 + #Sᶜ) * Real.log (Fintype.card M)) := by
  intro A _ _ _ k
  let D : Option ↥Sᶜ → Finset V := fun i => i.elim S fun v => {v.1}
  have hD : ∀ i, (D i).Nonempty := by rintro (_ | v); exacts [hS, singleton_nonempty _]
  let idx : V → Option ↥Sᶜ := fun v => if hvImpl : v ∈ S then none else some ⟨v, mem_compl.2 hvImpl⟩
  have hidx : ∀ i v, v ∈ D i ↔ idx v = i := by
    rintro (_ | u) v <;> by_cases hvImpl : v ∈ S <;> simp [D, idx, hvImpl, Subtype.ext_iff]
    exact fun h => mem_compl.1 u.2 (h ▸ hvImpl)
  have block : ∀ i, G.val (labelledTensor (equalityTensor (A := M) (D i ×ˢ univ)) fun p : V × A => y p.1 + k p.2) =
      (SetoidSubsetConvexHullTheory.integralIdentity y (D i) + Vleft k) * Real.log (Fintype.card M) := fun i => by
    rw [G.logCard_2, SetoidSubsetConvexHullTheory.integralIdentityIdentity_15 G (fun p : V × A => y p.1 + k p.2) ((hD i).product univ_nonempty),
      SetoidSubsetConvexHullTheory.integralIdentityIdentity_18 y k (hD i) univ_nonempty, vleftEqRange, ← Set.image_univ, ← coe_univ]
    rfl
  have res : IsRationalTensorRestriction (integralInProof (X := fun _ _ => M) fun i => equalityTensor (A := M) (D i ×ˢ (univ : Finset A)))
      (subalgebraInProof_23 (equalityTensor (A := M) S) A) := IsRationalTensorRestriction.sub' (fun p z => z (idx p.1)) fun z => by
    obtain ⟨a₀⟩ := ‹Nonempty A›
    simp only [integralInProof, subalgebraIdentity_4 _ a₀, equalityTensor, ← ite_and]
    have hblocks :
        (∀ i : Option ↥Sᶜ, ∀ u ∈ D i ×ˢ univ, ∀ v ∈ D i ×ˢ univ, z u i = z v i) ↔
          (∀ v a, z (v, a) (idx v) = z (v, a₀) (idx v)) ∧
            ∀ u ∈ S, ∀ v ∈ S, z (u, a₀) (idx u) = z (v, a₀) (idx v) := by
      constructor
      · intro h
        constructor
        · intro v a
          have hv : v ∈ D (idx v) := (hidx (idx v) v).2 rfl
          exact h (idx v) (v, a) (mem_product.2 ⟨hv, mem_univ a⟩)
            (v, a₀) (mem_product.2 ⟨hv, mem_univ a₀⟩)
        · intro u hu v hv
          rw [(hidx none u).1 hu, (hidx none v).1 hv]
          exact h none (u, a₀) (mem_product.2 ⟨hu, mem_univ a₀⟩)
            (v, a₀) (mem_product.2 ⟨hv, mem_univ a₀⟩)
      · intro h i p hp p' hp'
        have hi := (hidx i _).1 (mem_product.1 hp).1
        have hi' := (hidx i _).1 (mem_product.1 hp').1
        have h1 := h.1 p.1 p.2
        have h2 := h.1 p'.1 p'.2
        rw [hi] at h1
        rw [hi'] at h2
        rw [h1, h2]
        rcases i with _ | u
        · simpa only [hi, hi'] using h.2 _ (mem_product.1 hp).1 _ (mem_product.1 hp').1
        · rw [mem_singleton.1 (mem_product.1 hp).1, mem_singleton.1 (mem_product.1 hp').1]
    by_cases hglobal : (∀ v a, z (v, a) (idx v) = z (v, a₀) (idx v)) ∧
        ∀ u ∈ S, ∀ v ∈ S, z (u, a₀) (idx u) = z (v, a₀) (idx v)
    · rw [if_pos hglobal]
      exact Finset.prod_eq_one fun i _ => if_pos (hblocks.mpr hglobal i)
    · rw [if_neg hglobal]
      have hnot := mt hblocks.mp hglobal
      obtain ⟨i, hi⟩ := not_forall.mp hnot
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  refine le_trans (le_of_eq ?_) (G.finrankBound res _)
  have hnInProof : ∀ v, SetoidSubsetConvexHullTheory.integralIdentity y {v} = 0 := fun v => by rw [SetoidSubsetConvexHullTheory.integralIdentity, coe_singleton, Set.image_singleton, valueEqZero_55]
  rw [G.integralInProof _ fun i => neIffArbitrary _, G.logCard_2, SetoidSubsetConvexHullTheory.integralIdentityIdentity_15 G y hS, sum_congr rfl fun i _ => block i]
  simp only [Fintype.sum_option, D, Option.elim, hnInProof, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
  ring

theorem PolynomialVleftCondition.castSuccEqLast {G : Flat} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {y : V → EuclideanPlane} {c : ℝ}
    (e : ∀ v, Y v → X v) (he : ∀ v, Function.Injective (e v)) (h : ∀ z, S (fun v => e v (z v)) = T z)
    (h0 : ∀ x, S x ≠ 0 → ∀ v, x v ∈ Set.range (e v)) : PolynomialVleftCondition G S y c ↔ PolynomialVleftCondition G T y c := by
  classical
  have base := G.congr ⟨MaxCondition.castSuccEqLast e he h h0, MaxCondition.sub' e fun z => (h z).symm⟩ y
  refine forall₄_congr fun A _ _ _ => forall_congr' fun k => ?_
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have h' : ∀ z : ∀ p : V × A, Y p.1, subalgebraInProof_23 S A (fun p => e p.1 (z p)) = subalgebraInProof_23 T A z := fun z => by
    simp only [subalgebraIdentity_4 _ a₀, h]
    exact SetoidSubsetConvexHullTheory.hqEq (forall₂_congr fun v _ => (he v).eq_iff)
  have h0Impl : ∀ z, subalgebraInProof_23 S A z ≠ 0 → ∀ p, z p ∈ Set.range (e p.1) := fun z hz p => by
    rw [subalgebraIdentity_4 _ a₀, ne_eq, ite_eq_right_iff, Classical.not_imp] at hz
    exact (hz.1 p.1 p.2).symm ▸ h0 _ hz.2 p.1
  have maximalIdealIdentity : ProtectedCondition (subalgebraInProof_23 S A) (subalgebraInProof_23 T A) := ⟨MaxCondition.castSuccEqLast (fun p : V × A => e p.1) (fun p => he p.1) h' h0Impl,
    MaxCondition.sub' (fun p : V × A => e p.1) fun z => (h' z).symm⟩
  rw [base, G.congr maximalIdealIdentity]

section chain
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)]
variable {T : (∀ v, X v) → ℚ} {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

theorem EquivPermRangeChainData.polynomialLeInl (h : EquivPermRangeChainData T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 1 ≤ L) :
    G.val (labelledTensor T (inlInr_23 ξ L)) ≤ (L - 1) * logInProof_26 T (.inl true) + logInProof_26 T (.inl false) + ioiLog T ξ +
      logInProof_26 T (.inl false) * Y ^ 2 / 4 := SetoidSubsetConvexHullTheory.polynomialLeLog_3 h G hL

theorem EquivPermRangeChainData.maximalIdealIdentity (h : EquivPermRangeChainData T ξ Y Γ ρ) {L D δ Q : ℝ} (hL : 2 ≤ L) (hD : 0 ≤ D) (hδ : 0 ≤ δ)
    (inlInProof_59 : logInProof_26 T (.inl false) ≤ logInProof_26 T (.inl true) + δ) (hQ : ∀ s, logInProof_26 T (.inl s) * Y ^ 2 ≤ Q) :
    SecNilIsNilpotentSecData T (inlInr_23 ξ L) (L * logInProof_26 T (.inl true) + ioiLog T ξ - D)
      (logInProof_26 T (.inl true) - 4 * (D + δ + Q) / L) := fun G hf => SetoidSubsetConvexHullTheory.inlInrLog h G hL inlInProof_59 hQ hf hD hδ
end chain

end ArithmeticProofFramework.FlatRealization
