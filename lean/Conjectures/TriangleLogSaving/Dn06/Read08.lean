import Conjectures.TriangleLogSaving.Dn06.Decode
import Conjectures.TriangleLogSaving.Dn06.Test08
import Conjectures.TriangleLogSaving.Dn06.Prime02
import Conjectures.TriangleLogSaving.Dn06.Prime03
import Conjectures.TriangleLogSaving.Dn06.Prime05
import Conjectures.TriangleLogSaving.Dn06.Prime08
import Conjectures.TriangleLogSaving.Dn06.Prime09
import Conjectures.TriangleLogSaving.Dn06.Prime18
import Conjectures.TriangleLogSaving.Dn06.Prime19
import Conjectures.TriangleLogSaving.Dn06.Prime21
import Conjectures.TriangleLogSaving.Dn06.Prime22
import Conjectures.TriangleLogSaving.Dn06.Prime23

open Finset DN03
open scoped Classical
noncomputable section
namespace JDN

lemma at123947974 : reads 3197595809 123947974 ∧ C A 123947974 = 1 :=
  edge_unique (h := 123947974) (a := 3197595809) (z := 3321543783)
    ⟨mem3197595809,mem3321543783,by decide⟩ (Or.inl ⟨rfl,force3321543783⟩) (scr123947974 checkedRows)

lemma at889758526 : reads 3327801659 889758526 ∧ C A 889758526 = 1 :=
  edge_unique (h := 889758526) (a := 3327801659) (z := 730775784)
    ⟨mem3327801659,mem730775784,by decide⟩ (Or.inl ⟨rfl,force730775784⟩) (scr889758526 checkedRows)

lemma at192248566 : reads 3327801659 192248566 ∧ C A 192248566 = 1 :=
  edge_unique (h := 192248566) (a := 3327801659) (z := 33265824)
    ⟨mem3327801659,mem33265824,by decide⟩ (Or.inl ⟨rfl,force33265824⟩) (scr192248566 checkedRows)

lemma at1221891049 : reads 2146721189 1221891049 ∧ C A 1221891049 = 1 :=
  edge_unique (h := 1221891049) (a := 2146721189) (z := 3368612238)
    ⟨mem2146721189,mem3368612238,by decide⟩ (Or.inl ⟨rfl,force3368612238⟩) (scr1221891049 checkedRows)

lemma at304504292 : reads 3251560233 304504292 ∧ C A 304504292 = 1 :=
  edge_unique (h := 304504292) (a := 3251560233) (z := 69280124)
    ⟨mem3251560233,mem69280124,by decide⟩ (Or.inl ⟨rfl,force69280124⟩) (scr304504292 checkedRows)

lemma at157085757 : reads 3349562388 157085757 ∧ C A 157085757 = 1 :=
  edge_unique (h := 157085757) (a := 3349562388) (z := 19863744)
    ⟨mem3349562388,mem19863744,by decide⟩ (Or.inl ⟨rfl,force19863744⟩) (scr157085757 checkedRows)

end JDN
end
