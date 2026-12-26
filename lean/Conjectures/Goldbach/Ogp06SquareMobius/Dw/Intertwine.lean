import Conjectures.Goldbach.Ogp06SquareMobius.Dw.Relative

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Dw.Intertwine.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

/-! Naturality of all relative operators under changes of the coefficient module. -/
noncomputable section
namespace OGP.Dw.Rows
open R40.PAdic R44 Polynomial Module Finset
variable {p : ℕ} [hp : Fact p.Prime] (D : Scale p)
  {M N : Type} [AddCommGroup M] [Module ℂ_[p] M] [AddCommGroup N] [Module ℂ_[p] N]
  {S : End ℂ_[p] M} {T : End ℂ_[p] N} (F : M →ₗ[ℂ_[p]] N)

theorem powers_pass (h : ∀ x, F (S x) = T (F x)) (n : ℕ) (x : M) :
    F ((S^n) x) = (T^n) (F x) := by
  induction n with
  | zero => rfl
  | succ n e => rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,h,e]

theorem plug_pass (h : ∀ x, F (S x) = T (F x)) (P : ℤ[X]) (x : M) :
    F (plug S P x) = plug T P (F x) := by
  rw [plug_at,plug_at,map_sum]
  exact sum_congr rfl (fun _ _ => by rw [map_zsmul,powers_pass F h])

theorem op_pass (h : ∀ x, F (S x) = T (F x)) (P : Bi) (x : ℕ → M) (k : ℕ) :
    F (op (plug S) P x k) = op (plug T) P (fun n => F (x n)) k := by
  rw [op_at,op_at,map_sum]
  exact sum_congr rfl (fun _ _ => plug_pass F h _ _)

def applyAll (X : Array2 M) : Array2 N := fun j k => F (X j k)

theorem DU_pass (h : ∀ x, F (S x) = T (F x)) (P : Bi) (o : Bool) (X : Array2 M)
    (j k : ℕ) :
    F (DU D S P o X j k) = DU D T P o (applyAll F X) j k := by
  cases o <;> simp only [DU,Bool.false_eq_true,ite_true,ite_false,Pi.add_apply,Pi.smul_apply,
    map_add,map_nsmul,map_smul,op_pass F h,applyAll] <;> rfl

theorem DY_pass (h : ∀ x, F (S x) = T (F x)) (P : Bi) (X : Array2 M) (j k : ℕ) :
    F (DY D S P X j k) = DY D T P (applyAll F X) j k := by
  simp only [DY,second,Pi.add_apply,Pi.smul_apply,Q_at,map_add,map_nsmul,map_smul,
    op_pass F h,applyAll]; rfl

def blockOp (S : End ℂ_[p] M) (P : Bi) (o t : Bool) : End ℂ_[p] (Array2 M) where
  toFun X := if t then DU D S P o X else DY D S P X
  map_add' X Y := by
    funext j
    cases t
    · simp only [Bool.false_eq_true,ite_false,DY,second,Pi.add_apply,map_add,smul_add]
      abel
    cases o <;> simp only [DU,Bool.false_eq_true,ite_false,ite_true,Pi.add_apply,
      map_add,smul_add] <;> abel
  map_smul' c X := by
    funext j
    cases t
    · simp only [Bool.false_eq_true,ite_false,DY,second,Pi.smul_apply,map_smul,
        RingHom.id_apply,smul_add]
      rw [smul_comm c D.pi]
    cases o <;> simp only [DU,Bool.false_eq_true,ite_false,ite_true,Pi.smul_apply,
      map_smul,RingHom.id_apply,smul_add] <;> congr 1 <;> apply smul_comm

theorem block_pass (h : ∀ x, F (S x) = T (F x)) (P : Bi) (o t : Bool) (X : Array2 M)
    (j k : ℕ) :
    F (blockOp D S P o t X j k) = blockOp D T P o t (applyAll F X) j k := by
  cases t
  · exact DY_pass D F h _ _ _ _
  exact DU_pass D F h _ _ _ _ _

theorem block_true (P : Bi) (o : Bool) (X : Array2 M) :
    blockOp D S P o true X = DU D S P o X := rfl
theorem block_false (P : Bi) (o : Bool) (X : Array2 M) :
    blockOp D S P o false X = DY D S P X := rfl
end OGP.Dw.Rows
