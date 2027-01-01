import OrbitPolynomial
namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open GroupModel Filter Topology
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [Field E] {n : ℕ} {U D R : GroupModel F n}
    {Q : QuasiSplitModel F n} {k : Type} [Field k] [Finite k]
    [Algebra (RatFunc k) F] [FunctionField k F] [Algebra (RatFunc k) E] [FunctionField k E]
    {below : Ramanujan.Place E → Ramanujan.Place F}

open MvPolynomial
variable {d : ℕ}

namespace PolySection
variable (s : PolySection U d) (v : Ramanujan.Place F)

def mat (b : Bool) (x : Fin d → LocalField v) : Matrix (Fin n) (Fin n) (LocalField v) :=
  Matrix.of fun i j => eval₂ (embedLocal v) x (s.poly (b,i,j))

theorem continuous_mat (b : Bool) : Continuous (s.mat v b) :=
  continuous_matrix fun i j => continuous_value v (s.poly (b,i,j))

theorem entry_diagonal (x : Fin d → F) (i : MatrixSlot n) :
    eval₂ (embedLocal v) (diagonalVector v x) (s.poly i) =
    embedLocal v (entriesInv (s.point x).val i) := by
  rw [s.spec]
  change _ = embedLocal v (eval₂ (RingHom.id F) x (s.poly i))
  rw [eval₂_comp_left,RingHom.comp_id]
  rfl

theorem mat_true (x : Fin d → F) :
    s.mat v true (diagonalVector v x) = (U.atLocal v (s.point x)).val.val := by
  ext i j
  exact s.entry_diagonal v x (true,i,j)

theorem mat_false (x : Fin d → F) :
    s.mat v false (diagonalVector v x) = ((U.atLocal v (s.point x)).val⁻¹).val := by
  rw [← Subgroup.coe_inv,← map_inv]
  ext i j
  exact s.entry_diagonal v x (false,i,j)

theorem both (x : Fin d → LocalField v) :
    s.mat v true x * s.mat v false x = 1 ∧ s.mat v false x * s.mat v true x = 1 := by
  refine (dense_vector v).induction_on (p := fun y =>
    s.mat v true y * s.mat v false y = 1 ∧ s.mat v false y * s.mat v true y = 1) x ?_ ?_
  · exact (isClosed_eq ((s.continuous_mat v true).mul (s.continuous_mat v false))
      continuous_const).inter (isClosed_eq
        ((s.continuous_mat v false).mul (s.continuous_mat v true)) continuous_const)
  intro y
  rw [s.mat_true,s.mat_false]
  exact ⟨Units.val_inv _,Units.inv_val _⟩
end PolySection
