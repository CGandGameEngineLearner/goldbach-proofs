import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.BuildBox
import Conjectures.CenterManuscripts.FieldPrimaryRank.Limit

namespace PRank
noncomputable section
open scoped Classical
open NumberField WeierstrassCurve FieldSysCommon

open Computable
lemma Adic.modulusC : Computable modulus := by
  let f (n : ℕ) : ℕ := Nat.rec 1 (fun i c => i.succ * c) n
  have hf : Computable f := Computable.nat_rec Computable.id (const 1)
    (Primrec.nat_mul.to_comp.comp (Primrec.succ.to_comp.comp (fst.comp snd))
      (snd.comp snd)).to₂
  have eq (n : ℕ) : f n = n.factorial := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.factorial_succ,← ih]
  exact (Build.expC.comp hf Primrec.succ.to_comp).of_eq (fun n => by rw [eq];rfl)

end
end PRank
