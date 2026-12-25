module

public import Mathlib

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

def arithmeticAction {R : Type} [CommRing R] (W : Type u) [AddCommGroup W] [Module R W] {ι κ : Type} [Fintype ι]
    (t : Matrix κ ι R) : (ι → W) →ₗ[R] (κ → W) where
  toFun x k := ∑ i, t k i • x i
  map_add' x y := by ext k; simp [Finset.sum_add_distrib]
  map_smul' c x := by ext k; simp [Finset.smul_sum, smul_comm c]
def directSum {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι κ : Type}
    (A : Submodule R (ι → W)) (B : Submodule R (κ → W)) : Submodule R (ι ⊕ κ → W) :=
  A.comap (LinearMap.funLeft R W Sum.inl) ⊓ B.comap (LinearMap.funLeft R W Sum.inr)

section Calculus
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι κ μ ι' κ' : Type}

theorem arithmeticActionEqSum [Fintype ι] (t : Matrix κ ι R) (x : ι → W) (k : κ) : arithmeticAction W t x k = ∑ i, t k i • x i := rfl
theorem arithmeticActionIdentity_12 [Fintype ι] [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) :
    arithmeticAction W (s * t) = arithmeticAction W s ∘ₗ arithmeticAction W t := by
  ext1 x; funext m
  simp only [arithmeticActionEqSum, LinearMap.comp_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm
theorem arithmeticActionIdentity_4 [Fintype ι] [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) (x : ι → W) :
    arithmeticAction W s (arithmeticAction W t x) = arithmeticAction W (s * t) x := by rw [arithmeticActionIdentity_12]; rfl
@[simp] theorem arithmeticActionEqLinearMap [Fintype ι] [DecidableEq ι] : arithmeticAction W (1 : Matrix ι ι R) = LinearMap.id := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [arithmeticActionEqSum, Matrix.one_apply]
@[simp] theorem arithmeticActionEqZero_2 [Fintype ι] : arithmeticAction W (0 : Matrix κ ι R) = 0 := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [arithmeticActionEqSum]
theorem arithmeticActionIdentity_26 [Fintype ι] (s t : Matrix κ ι R) : arithmeticAction W (s + t) = arithmeticAction W s + arithmeticAction W t := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [arithmeticActionEqSum, add_smul, Finset.sum_add_distrib]
theorem arithmeticActionIdentity_28 [Fintype ι] (t : Matrix κ ι R) : arithmeticAction W (-t) = -arithmeticAction W t := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [arithmeticActionEqSum]
theorem arithmeticActionIdentity_110 [Fintype ι] (s t : Matrix κ ι R) : arithmeticAction W (s - t) = arithmeticAction W s - arithmeticAction W t := by
  rw [sub_eq_add_neg, arithmeticActionIdentity_26, arithmeticActionIdentity_28, sub_eq_add_neg]
theorem arithmeticActionIdentity_22 [Fintype ι] (c : R) (t : Matrix κ ι R) : arithmeticAction W (c • t) = c • arithmeticAction W t := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [arithmeticActionEqSum, Finset.smul_sum, mul_smul]
theorem arithmeticActionEqZero [Fintype ι] (x : ι → W) : arithmeticAction W (0 : Matrix κ ι R) x = 0 := by rw [arithmeticActionEqZero_2]; rfl
theorem arithmeticActionIdentity_5 [Fintype ι] (s t : Matrix κ ι R) (x : ι → W) : arithmeticAction W (s + t) x = arithmeticAction W s x + arithmeticAction W t x := by
  rw [arithmeticActionIdentity_26]; rfl
theorem arithmeticActionIdentity_11 [Fintype ι] (t : Matrix κ ι R) (x : ι → W) : arithmeticAction W (-t) x = -arithmeticAction W t x := by rw [arithmeticActionIdentity_28]; rfl
theorem arithmeticActionIdentity_8 [Fintype ι] (s t : Matrix κ ι R) (x : ι → W) : arithmeticAction W (s - t) x = arithmeticAction W s x - arithmeticAction W t x := by
  rw [arithmeticActionIdentity_110]; rfl
theorem actIdentity [Fintype ι] (c : R) (t : Matrix κ ι R) (x : ι → W) : arithmeticAction W (c • t) x = c • arithmeticAction W t x := by
  rw [arithmeticActionIdentity_22]; rfl
theorem arithmeticActionEqEval [Fintype ι] [DecidableEq ι] (x : ι → W) : arithmeticAction W (1 : Matrix ι ι R) x = x := by rw [arithmeticActionEqLinearMap]; rfl
theorem arithmeticActionIdentity [Fintype ι] [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) (x : ι → W) :
    arithmeticAction W (s * t) x = arithmeticAction W s (arithmeticAction W t x) := (arithmeticActionIdentity_4 s t x).symm
theorem arithmeticActionEqElim [Fintype ι] (s : Matrix κ ι R) (t : Matrix κ' ι R) (x : ι → W) :
    arithmeticAction W (Matrix.fromRows s t) x = Sum.elim (arithmeticAction W s x) (arithmeticAction W t x) := by
  funext k; cases k <;> simp [arithmeticActionEqSum]
theorem arithmeticActionIdentity_6 [Fintype ι] [Fintype ι'] (s : Matrix κ ι R) (t : Matrix κ ι' R) (x : ι ⊕ ι' → W) :
    arithmeticAction W (Matrix.fromCols s t) x = arithmeticAction W s (fun i => x (.inl i)) + arithmeticAction W t fun k => x (.inr k) := by
  funext k; simp [arithmeticActionEqSum, Fintype.sum_sum_type]
theorem arithmeticActionEqElim_2 [Fintype ι] [Fintype ι'] (a : Matrix κ ι R) (b : Matrix κ ι' R) (c : Matrix κ' ι R)
    (d : Matrix κ' ι' R) (x : ι ⊕ ι' → W) : arithmeticAction W (Matrix.fromBlocks a b c d) x =
      Sum.elim (arithmeticAction W a (fun i => x (.inl i)) + arithmeticAction W b fun k => x (.inr k))
        (arithmeticAction W c (fun i => x (.inl i)) + arithmeticAction W d fun k => x (.inr k)) := by
  funext k; cases k <;> simp [arithmeticActionEqSum, Fintype.sum_sum_type]
theorem arithmeticActionIdentity_18 [Fintype ι] [Fintype ι'] (t : Matrix κ ι R) (f : κ' → κ) (e : ι' ≃ ι) (x : ι' → W) :
    arithmeticAction W (t.submatrix f e) x = arithmeticAction W t (x ∘ e.symm) ∘ f := by
  funext k
  simp only [arithmeticActionEqSum, Matrix.submatrix_apply, Function.comp_apply]
  exact Fintype.sum_equiv e _ _ fun i => by simp

open Classical in
def selImpl (R : Type) [CommRing R] (f : κ → ι) : Matrix κ ι R := fun k i => if i = f k then 1 else 0
@[simp] theorem arithmeticActionEqLinearMap_2 [Fintype ι] (f : κ → ι) : arithmeticAction W (selImpl R f) = LinearMap.funLeft R W f := by
  refine LinearMap.ext fun x => funext fun k => ?_
  rw [arithmeticActionEqSum, Finset.sum_eq_single (f k) (fun i _ h => by simp [selImpl, h]) (by simp)]
  simp [selImpl, LinearMap.funLeft_apply]
theorem arithmeticActionIdentity_7 [Fintype ι] (f : κ → ι) (x : ι → W) : arithmeticAction W (selImpl R f) x = x ∘ f := by
  rw [arithmeticActionEqLinearMap_2]; rfl
theorem selIdentity [Fintype κ] (g : μ → κ) (f : κ → ι) : selImpl R g * selImpl R f = selImpl R (f ∘ g) := by
  ext m i
  rw [Matrix.mul_apply, Finset.sum_eq_single (g m) (fun i _ h => by simp [selImpl, h]) (by simp)]
  simp [selImpl]
theorem oneIdentity_6 [DecidableEq ι] : selImpl R (id : ι → ι) = 1 := by
  ext i j; simp [selImpl, Matrix.one_apply, eq_comm]
theorem mulVecLinInProof_2 {S : Type} [CommRing S] (φ : R →+* S) (f : κ → ι) : (selImpl R f).map φ = selImpl S f := by
  ext k i; simp [selImpl, apply_ite φ]
theorem directSumSubmodulesIffInl_3 {A : Submodule R (ι → W)} {B : Submodule R (κ → W)} {x : ι ⊕ κ → W} :
    x ∈ directSum A B ↔ (fun i => x (.inl i)) ∈ A ∧ (fun k => x (.inr k)) ∈ B := Iff.rfl
end Calculus

end ArithmeticProofFramework
