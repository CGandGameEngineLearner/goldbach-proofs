import Conjectures.GeneralizedRamanujan.CuspidalLocalFactor
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Module
noncomputable section
variable {A : Type} [Group A] [TopologicalSpace A]
    (D : LeviDecomposition A)

def wholeGroup (h : D.L = ⊤) : D.L ≃ₜ* A where
  toFun := Subtype.val
  invFun a := ⟨a,by rw [h]; trivial⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := by fun_prop

theorem whole_proj (h : D.L = ⊤) (g : D.P) :
    D.proj g = (wholeGroup D h).symm g.val := by
  exact D.retract ((wholeGroup D h).symm g.val)

theorem whole_radical (h : D.L = ⊤) : D.U = ⊥ := by
  rw [← D.radical]
  apply eq_bot_iff.mpr
  rintro a ⟨b,hb,rfl⟩
  change D.proj b = 1 at hb
  rw [whole_proj D h] at hb
  exact congrArg Subtype.val hb
