module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.PadicTensorValuations.GNonnegSSup

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
variable {V : Type} {X Y Λ : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] {n : ℕ}

set_option linter.unusedSectionVars false

section count
variable {A L : Type} [Fintype A]

open Classical in
def logLeFinrank (c : A → L) (a : Fin n → A) (l : L) : ℕ := #{i | c (a i) = l}

open Classical in
theorem addStrictBound_3 (c : A → L) (a : Fin n → A) (l : L) : logLeFinrank c a l < n + 1 :=
  Nat.lt_succ_of_le ((card_filter_le _ _).trans (by simp))

theorem sumIdentity_28 [Fintype L] (c : A → L) (a : Fin n → A) (f : L → ℝ) :
    ∑ i, f (c (a i)) = ∑ l, f l * logLeFinrank c a l := by
  classical
  rw [← sum_fiberwise univ fun i => c (a i)]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_congr rfl fun i hi => congrArg f (mem_filter.1 hi).2, sum_const, nsmul_eq_mul, mul_comm, logLeFinrank]

theorem keySumIdentityEq (c : A → L) {a b : Fin n → A} (h : logLeFinrank (fun x => x) a = logLeFinrank (fun x => x) b) :
    logLeFinrank c a = logLeFinrank c b := by
  classical
  have key : ∀ (a : Fin n → A) l, (logLeFinrank c a l : ℝ) = ∑ x, (if c x = l then 1 else 0 : ℝ) * logLeFinrank (fun x => x) a x :=
    fun a l => by rw [← sumIdentity_28 (fun x => x) a fun x => if c x = l then 1 else 0]; simp [logLeFinrank]
  funext l
  exact Nat.cast_injective (R := ℝ) (by rw [key, key, h])

end count

theorem notForallProdEqZero {R : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (f : ∀ v, X v → Y v) (p : ∀ v, X v → Prop)
    (hR : ∀ x, (∀ v, p v (x v)) → R x = T fun v => f v (x v)) (hR0Impl : ∀ x, ¬(∀ v, p v (x v)) → R x = 0) :
    MaxCondition R T := by
  classical
  refine MaxCondition.intermediateFieldGt (fun v a => if p v a then 1 else 0) f fun x => ?_
  by_cases hp : ∀ v, p v (x v)
  · simp [hp, hR x hp]
  · obtain ⟨v, hvImpl⟩ := not_forall.1 hp
    rw [hR0Impl x hp, prod_eq_zero (mem_univ v) (by simp [hvImpl]), zero_mul]

variable (c : ∀ v, X v → Λ v) (T : (∀ v, X v) → ℚ)

theorem iteEqLeftEq {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v} (h : ∀ v, logLeFinrank (c v) (z v) = τ v) :
    zMemRange c T n τ z = tensorPower n T z := ite_eq_left fun v l => congrFun (h v) l

theorem valueEqZero_70 {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v} (h : ¬∀ v, logLeFinrank (c v) (z v) = τ v) :
    zMemRange c T n τ z = 0 := ite_eq_right fun h' => h fun v => funext (h' v)

variable {c T}

theorem finProdFinEquivEq {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v} (h : zMemRange c T n τ z ≠ 0) :
    ∀ v, logLeFinrank (c v) (z v) = τ v := by_contra fun h' => h (valueEqZero_70 c T h')

theorem valueNeZero_54 {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v} (h : zMemRange c T n τ z ≠ 0) : tensorPower n T z ≠ 0 :=
  iteEqLeftEq c T (finProdFinEquivEq h) ▸ h

theorem sumIdentity_38 [∀ v, Fintype (Λ v)] (β : ∀ v, Λ v → ℝ) {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v}
    (h : ∀ v, logLeFinrank (c v) (z v) = τ v) : gNonneg β τ = ∑ v, ∑ i, β v (c v (z v i)) :=
  sum_congr rfl fun v _ => by rw [sumIdentity_28, h]

theorem finProdFinEquivInProof_2 (c : ∀ v, X v → Λ v) (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v, Λ v → ℕ) : MaxCondition (zMemRange c T n τ) (tensorPower n T) :=
  notForallProdEqZero (fun _ a => a) (fun v a => logLeFinrank (c v) a = τ v) (fun _ => iteEqLeftEq c T)
    fun _ => valueEqZero_70 c T

def finProdFinEquivInProof (c : ∀ v, X v → Λ v) (z : ∀ v, Fin n → X v) (v : V) (l : Λ v) : Fin (n + 1) := ⟨logLeFinrank (c v) (z v) l, addStrictBound_3 ..⟩

theorem iffFunextIffExtIff {z : ∀ v, Fin n → X v} {τ : ∀ v, Λ v → Fin (n + 1)} :
    finProdFinEquivInProof c z = τ ↔ ∀ v, logLeFinrank (c v) (z v) = fun l => (τ v l : ℕ) := by
  simp only [funext_iff, Fin.ext_iff, finProdFinEquivInProof]

theorem sumIdentity_146 [∀ v, Fintype (Λ v)] [∀ v, DecidableEq (Λ v)]
    (U : (∀ v, Λ v → Fin (n + 1)) → (∀ v, Fin n → X v) → ℚ)
    (hU : ∀ τ z, ¬(∀ v, logLeFinrank (c v) (z v) = fun l => (τ v l : ℕ)) → U τ z = 0) (z : ∀ v, Fin n → X v) :
    (∑ τ, U τ) z = U (finProdFinEquivInProof c z) z := by
  rw [Finset.sum_apply]
  exact sum_eq_single _ (fun τ _ hτ => hU τ z fun h => hτ (iffFunextIffExtIff.2 h).symm) (by simp)

theorem logEqNegMulLog [∀ v, Fintype (Λ v)] [∀ v, DecidableEq (Λ v)] (c : ∀ v, X v → Λ v) (T : (∀ v, X v) → ℚ) (n : ℕ) :
    ∑ τ : ∀ v, Λ v → Fin (n + 1), zMemRange c T n (fun v l => τ v l) = tensorPower n T := by
  funext z
  rw [sumIdentity_146 (c := c) _ fun _ _ => valueEqZero_70 c T]
  exact iteEqLeftEq c T fun _ => rfl

theorem addEqCard [∀ v, Fintype (Λ v)] [∀ v, DecidableEq (Λ v)] (n : ℕ) :
    Real.log (Fintype.card (∀ v, Λ v → Fin (n + 1))) = (∑ v, (Fintype.card (Λ v) : ℝ)) * Real.log (n + 1) := by
  simp [prod_pow_eq_pow_sum]

def matrixInProof_137 (X : Type) (m n : ℕ) : (Fin m → Fin n → X) ≃ (Fin (m * n) → X) :=
  (Equiv.curry _ _ _).symm.trans (finProdFinEquiv.arrowCongr (Equiv.refl X))

theorem matrixEqProd_8 {M : Type} [CommMonoid M] {m : ℕ} (f : (∀ v, X v) → M) (z : ∀ v, Fin m → Fin n → X v) :
    (∏ k, f fun v => matrixInProof_137 (X v) m n (z v) k) = ∏ j, ∏ i, f fun v => z v j i := by
  rw [← Fintype.prod_prod_type', ← finProdFinEquiv.prod_comp]
  simp [matrixInProof_137, Function.uncurry]

theorem matrixIdentity_246 {m : ℕ} (T : (∀ v, X v) → ℚ) (z : ∀ v, Fin m → Fin n → X v) :
    (tensorPower (m * n) T fun v => matrixInProof_137 (X v) m n (z v)) = tensorPower m (tensorPower n T) z := matrixEqProd_8 T z

theorem matrixEqSum_6 {A : Type} {m : ℕ} (f : A → ℝ) (a : Fin m → Fin n → A) :
    ∑ k, f (matrixInProof_137 A m n a k) = ∑ j, ∑ i, f (a j i) := by
  rw [← Fintype.sum_prod_type', ← finProdFinEquiv.sum_comp]
  simp [matrixInProof_137, Function.uncurry]

end ArithmeticProofFramework.FlatRealization
