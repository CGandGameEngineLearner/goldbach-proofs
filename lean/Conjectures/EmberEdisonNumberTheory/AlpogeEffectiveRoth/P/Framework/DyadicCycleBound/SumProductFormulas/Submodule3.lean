module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.Index

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open Fintype (card)
noncomputable section
variable {S : Type} [Fintype S] {D lo hi : ℕ}

def submoduleInProof_251 : {B : ℕ} → (Fin B → S → S → submoduleInProof_3) → (S → submoduleInProof_3) → S → submoduleInProof_3
  | 0, _, v => v
  | _ + 1, matrixInProof_24, v => fun s => ∑ s', matrixInProof_24 0 s s' * submoduleInProof_251 (fun c => matrixInProof_24 c.succ) v s'

lemma submoduleEqMatrix_6 {B : ℕ} (matrixInProof_24 : Fin (B + 1) → S → S → submoduleInProof_3) (v : S → submoduleInProof_3) (s : S) :
    submoduleInProof_251 matrixInProof_24 v s = ∑ s', matrixInProof_24 0 s s' * submoduleInProof_251 (fun c => matrixInProof_24 c.succ) v s' := rfl

lemma submoduleEqMatrix_3 {B : ℕ} (u : S → submoduleInProof_3) (matrixInProof_24 : Fin (B + 1) → S → S → submoduleInProof_3) (v : S → submoduleInProof_3) :
    ∑ s, u s * submoduleInProof_251 matrixInProof_24 v s = ∑ s', (∑ s, u s * matrixInProof_24 0 s s') * submoduleInProof_251 (fun c => matrixInProof_24 c.succ) v s' := by
  simp only [submoduleEqMatrix_6 matrixInProof_24, mul_sum, sum_mul, mul_assoc]
  exact sum_comm

lemma consInProof_18 {n : ℕ} (G : (Fin (n + 1) → S) → submoduleInProof_3) :
    ∑ sg, G sg = ∑ s, ∑ sg : Fin n → S, G (Fin.cons s sg) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => S) _ _ fun _ => rfl).symm

lemma lastEqSubmodule {B : ℕ} (u : S → submoduleInProof_3) (matrixInProof_24 : Fin B → S → S → submoduleInProof_3) (v : S → submoduleInProof_3) :
    ∑ sg : Fin (B + 1) → S, u (sg 0) * v (sg (.last B)) * ∏ c, matrixInProof_24 c (sg c.castSucc) (sg c.succ) =
      ∑ s, u s * submoduleInProof_251 matrixInProof_24 v s := by
  induction B generalizing u with
  | zero => rw [consInProof_18]; simp [submoduleInProof_251]
  | succ B ih =>
    rw [submoduleEqMatrix_3, ← ih, consInProof_18, sum_comm]
    refine sum_congr rfl fun sg _ => ?_
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun s _ => ?_
    rw [Fin.prod_univ_succ]
    simp only [← Fin.succ_last, Fin.cons_succ, Fin.cons_zero, Fin.castSucc_zero, ← Fin.succ_castSucc]
    ring

lemma submoduleMatrix_94 {B : ℕ} {matrixInProof_24 : Fin B → S → S → submoduleInProof_3} {v : S → submoduleInProof_3} (h : ∀ c s s', CoeffSupportCondition lo hi (matrixInProof_24 c s s'))
    (hvImpl : ∀ s, CoeffSupportCondition lo hi (v s)) (s : S) : CoeffSupportCondition lo hi (submoduleInProof_251 matrixInProof_24 v s) := by
  induction B generalizing s with
  | zero => exact hvImpl s
  | succ B ih => exact CoeffSupportCondition.mprInProof fun s' _ => (h 0 s s').mul (ih (fun c => h c.succ) s')

lemma submoduleLePow_6 {B g m : ℕ} {matrixInProof_24 : Fin B → S → S → submoduleInProof_3} {v : S → submoduleInProof_3} (hS : card S ≤ 2 ^ g)
    (h : ∀ c s s', idealEqLog D (matrixInProof_24 c s s') ≤ 2 ^ m) (hvImpl : ∀ s, idealEqLog D (v s) ≤ 2 ^ m) (s : S) :
    idealEqLog D (submoduleInProof_251 matrixInProof_24 v s) ≤ 2 ^ (B * (g + m) + m) := by
  induction B generalizing s with
  | zero => simpa [submoduleInProof_251] using hvImpl s
  | succ B ih =>
    refine (sumBound_2 _ _).trans ((sumLePow_2 hS fun s' =>
      mulLePow_9 (h 0 s s') (ih (fun c => h c.succ) s')).trans (le_of_eq ?_))
    congr 1
    ring

end
end ArithmeticProofFramework.DyadicCycleBound
