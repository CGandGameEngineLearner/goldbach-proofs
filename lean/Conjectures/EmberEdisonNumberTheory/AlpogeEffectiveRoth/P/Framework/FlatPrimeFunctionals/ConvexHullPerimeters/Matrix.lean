module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.LimDefault

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TensorFamilyValuation
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G : ℝ}
variable (ψ : FamNodeData P B G)

theorem aLeB_14 {a b C : ℝ} (D : ℕ) (hC : 0 ≤ C) (h : ∀ n : ℕ, n * a ≤ n * b + C * Real.log (D * n + 1 : ℕ)) :
    a ≤ b := by
  have l1 : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have l2Impl := (tendsto_const_nhds (x := b)).add
    (((tendsto_const_div_atTop_nhds_zero_nat (Real.log (D + 1))).add l1).const_mul C)
  rw [add_zero, mul_zero, add_zero] at l2Impl
  refine ge_of_tendsto l2Impl (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have : Real.log (D * n + 1 : ℕ) ≤ Real.log (D + 1) + Real.log n := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    push_cast; linarith
  have h2 := (h n).trans (add_le_add_right (mul_le_mul_of_nonneg_left this hC) _)
  refine le_of_mul_le_mul_left (h2.trans_eq ?_) (zero_lt_one.trans_le hn')
  field_simp

theorem famIdentity_16 {Y : V → Type} [∀ v, Fintype (Y v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0)
    (hT : T ≠ 0) (y : V → P) :
    ψ.val (FamImpl.famInProof_6 B (tensorKroneckerProduct S T)) y = ψ.val (FamImpl.famInProof_6 B S) y + ψ.val (FamImpl.famInProof_6 B T) y := by
  rw [← ψ.mul y (famIff.2 hS) (famIff.2 hT)]
  exact supportMonomialEqStep ψ (ZXCondition.zXConditionY (Equiv.prodPUnit _).symm default (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl)
    (ZXCondition.zXConditionY (Equiv.prodPUnit _) default (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl)

theorem famIntegral {n : ℕ} {T : Fin n → (∀ v, X v) → ℚ} (h : ∀ i, T i ≠ 0) (y : V → P) :
    ψ.val (FamImpl.famInProof_6 B (integralInProof (X := fun _ => X) T)) y = ∑ i, ψ.val (FamImpl.famInProof_6 B (T i)) y := by
  rw [← sumIdentity_149 ψ _ (fun i => famIff.2 (h i))]
  exact supportMonomialEqStep ψ (ZXCondition.zXConditionY (Equiv.ofUnique ..) default (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl)
    (ZXCondition.zXConditionY (Equiv.ofUnique ..) default (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl)

def matrixInProof_112 {n : ℕ} (σ : Fin n → Bool) : Fin (n + 1) :=
  ⟨Fintype.card {i // σ i = true}, Nat.lt_succ_of_le ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n))⟩

theorem existsCardCardComplEqCardCompl {n : ℕ} {σ τ : Fin n → Bool} (h : matrixInProof_112 σ = matrixInProof_112 τ) :
    ∃ e : Fin n ≃ Fin n, ∀ i, σ (e i) = τ i := by
  have h1 : Fintype.card {i // τ i = true} = Fintype.card {i // σ i = true} := (congrArg Fin.val h).symm
  have h2 : Fintype.card {i // τ i = false} = Fintype.card {i // σ i = false} := by
    have := Fintype.card_compl_eq_card_compl _ _ h1
    simpa only [Bool.not_eq_true] using this
  exact ⟨Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (by cases c; exacts [h2, h1]),
    Equiv.ofFiberEquiv_map _⟩

theorem famLeMax (hG : 0 < G) {S T : (∀ v, X v) → ℚ} (y : V → P) (hS : S ≠ 0) (hT : T ≠ 0) (h : S + T ≠ 0) :
    ψ.val (FamImpl.famInProof_6 B (S + T)) y ≤ max (ψ.val (FamImpl.famInProof_6 B S) y) (ψ.val (FamImpl.famInProof_6 B T) y) +
      ψ.val (FamImpl.famInProof_6 B (equalityTensor (A := Bool) (univ : Finset V))) y := by
  rcases isEmpty_or_nonempty V with _ | _
  · rw [ψ.rulesCondition _ y fun u => isEmptyElim u]
    exact add_nonneg (le_max_of_le_left (valueNonneg_3 ..)) (valueNonneg_3 ..)
  refine aLeB_14 1 hG.le fun n => ?_
  let t : (Fin n → Bool) → (∀ v, Fin n → X v) → ℚ := fun σ => integralInProof (X := fun _ => X) fun i => cond (σ i) S T
  have hc : ∀ β : Bool, cond β S T ≠ 0 := fun β => by cases β <;> assumption
  have expand : FamImpl.famInProof_6 B (integralInProof (X := fun _ => X) fun _ : Fin n => S + T) =
      ∑ k : Fin (n + 1), FamImpl.famInProof_6 B (∑ σ : {σ // matrixInProof_112 σ = k}, t σ) := by
    funext z w x
    simp only [Finset.sum_apply, FamImpl.famInProof_6, Fintype.sum_fiberwise matrixInProof_112 fun σ => t σ x]
    simp only [t, integralInProof]
    rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) fun i β => cond β S T fun v => x v i]
    simp
  have h1 := famIntegral ψ (T := fun _ : Fin n => S + T) (fun _ => h) y
  have h0 := (famIff (B := B)).2 (integralNeZero (X := fun _ => X) (T := fun _ : Fin n => S + T) fun _ => h)
  rw [expand] at h1 h0
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  rw [← h1, one_mul]
  refine (infinitePlaceLeLogHeight ψ hG _ y (fun k hk => ?_) h0).trans_eq (by rw [Fintype.card_fin])
  obtain ⟨σ₀⟩ : Nonempty {σ // matrixInProof_112 σ = k} := by
    by_contra hNeInProof
    rw [not_nonempty_iff] at hNeInProof
    exact hk (by rw [sum_of_isEmpty]; rfl)
  have : Nonempty {σ // matrixInProof_112 σ = k} := ⟨σ₀⟩
  have r1 : ∀ σ : {σ // matrixInProof_112 σ = k}, IsRationalTensorRestriction (t σ) (t σ₀) := fun σ => by
    obtain ⟨e, he⟩ := existsCardCardComplEqCardCompl (σ.2.trans σ₀.2.symm)
    refine IsRationalTensorRestriction.sub' (fun v a i => a (e i)) fun x => ?_
    simp only [t, integralInProof, ← he]
    exact (e.prod_comp fun i => cond (σ.1 i) S T fun v => x v i).symm
  have r2 : IsRationalTensorRestriction (equalityTensor (A := {σ // matrixInProof_112 σ = k}) (univ : Finset V)) (tensorPower n (equalityTensor (A := Bool) univ)) :=
    (embeddingNonemptyOfCardLe _ (Fintype.card_subtype_le _)).finrankBound.trans (ofIsomorphicEquiv_3 univ n).2.finrankBound
  refine (valueNonnegLe ψ (ZXCondition.zXConditionFam_5 (IsRationalTensorRestriction.mprInProof r1))).trans ?_
  rw [famIdentity_16 ψ (neIffArbitrary _) (integralNeZero fun i => hc _), mul_add, add_comm]
  refine add_le_add ?_ ((valueNonnegLe ψ (ZXCondition.zXConditionFam_5 r2)).trans_eq ?_)
  · rw [famIntegral ψ fun i => hc _]
    refine (sum_le_card_nsmul _ _ _ fun i _ => ?_).trans_eq (by rw [card_univ, Fintype.card_fin, nsmul_eq_mul])
    cases σ₀.1 i
    exacts [le_max_right .., le_max_left ..]
  · rw [integralIdentity_4, famIntegral ψ fun _ => neIffArbitrary _]; simp

theorem logIdentity_14 (hG : 0 < G) : ∃ F : TensorValuation P, ψ.StrictDerivationCondition F id id :=
  ⟨{ val := fun x => ψ.val (FamImpl.famInProof_6 B x.T) x.y
     zero := fun y => ψ.zero y
     mono := fun _ _ _ h _ => valueNonnegLe ψ (ZXCondition.zXConditionFam_5 h)
     mul := fun _ _ y hS hT => famIdentity_16 ψ hS hT y
     push := fun h _ y h0 => ψ.push h y (famIff.2 h0)
     add := fun _ _ y hS hT h => famLeMax ψ hG y hS hT h
     const := fun T y h => ψ.rulesCondition T y h }, fun _ _ => rfl⟩

omit [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] in
theorem mulEqFinProdFinEquiv (T : FamImpl B Z W V X) (m ν : ℕ)
    (u : Fin m → B → (Fin ν → Z) → Fin ν → W) (θ : Fin m → B → (Fin ν → Z) → ℚ)
    (hθ : ∀ s b z, θ s b z = 0 ∨ θ s b z = 1) :
    ∃ u' θ', (∀ b z, θ' b z = 0 ∨ θ' b z = 1) ∧ ∀ x : ∀ v, Fin (m * ν) → X v,
      (T.finrankEqSubmodule (m * ν)).fderivEqMul u' θ' x =
        ∏ s, (T.finrankEqSubmodule ν).fderivEqMul (u s) (θ s) fun v i => x v (finProdFinEquiv (s, i)) := by
  classical
  refine ⟨fun b z k => u (finProdFinEquiv.symm k).1 b (fun i => z (finProdFinEquiv ((finProdFinEquiv.symm k).1, i)))
    (finProdFinEquiv.symm k).2, fun b z => ∏ s, θ s b fun i => z (finProdFinEquiv (s, i)), fun b z => ?_,
    fun x => ?_⟩
  · by_cases h : ∀ s, θ s b (fun i => z (finProdFinEquiv (s, i))) = 1
    · exact Or.inr (prod_eq_one fun s _ => h s)
    · obtain ⟨s, hs⟩ := not_forall.1 h
      exact Or.inl (prod_eq_zero (mem_univ s) ((hθ ..).resolve_right hs))
  · let e : (B → Fin (m * ν) → Z) ≃ (Fin m → B → Fin ν → Z) :=
      { toFun := fun z s b i => z b (finProdFinEquiv (s, i))
        invFun := fun z b k => z (finProdFinEquiv.symm k).1 b (finProdFinEquiv.symm k).2
        left_inv := fun z => by funext b k; simp only [Prod.mk.eta, Equiv.apply_symm_apply]
        right_inv := fun z => by funext s b i; simp only [Equiv.symm_apply_apply] }
    simp only [FamImpl.fderivEqMul, FamImpl.finrankEqSubmodule]
    rw [prod_univ_sum, Fintype.piFinset_univ, ← e.sum_comp]
    refine sum_congr rfl fun z _ => ?_
    rw [prod_mul_distrib, prod_comm (s := (univ : Finset B)), ← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
    simp only [Equiv.symm_apply_apply]
    rfl

end ArithmeticProofFramework.FlatRealization.TensorFamilyValuation
