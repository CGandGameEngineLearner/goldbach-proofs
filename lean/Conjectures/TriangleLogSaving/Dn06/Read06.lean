import Conjectures.TriangleLogSaving.Dn06.Decode
import Conjectures.TriangleLogSaving.Dn06.Test06
import Conjectures.TriangleLogSaving.Dn06.Prime01
import Conjectures.TriangleLogSaving.Dn06.Prime02
import Conjectures.TriangleLogSaving.Dn06.Prime07
import Conjectures.TriangleLogSaving.Dn06.Prime10
import Conjectures.TriangleLogSaving.Dn06.Prime11
import Conjectures.TriangleLogSaving.Dn06.Prime15
import Conjectures.TriangleLogSaving.Dn06.Prime16
import Conjectures.TriangleLogSaving.Dn06.Prime18
import Conjectures.TriangleLogSaving.Dn06.Prime21

open Finset DN03
open scoped Classical
noncomputable section
namespace JDN

lemma at447625966 : reads 3112563834 447625966 :=
  edge_other (h := 447625966) (a := 2664937868) (z := 3112563834)
    ⟨mem2664937868,mem3112563834,by decide⟩ (Or.inr ⟨rfl,force2664937868⟩) (scr447625966 checkedRows) (v := 2163926244) (by decide) force1716300278 force2163926244

lemma at131993306 : reads 2781109739 131993306 ∧ C A 131993306 = 1 :=
  edge_unique (h := 131993306) (a := 2649116433) (z := 2781109739)
    ⟨mem2649116433,mem2781109739,by decide⟩ (Or.inr ⟨rfl,force2649116433⟩) (scr131993306 checkedRows)

lemma at97042679 : reads 3131935959 97042679 ∧ C A 97042679 = 1 :=
  edge_unique (h := 97042679) (a := 3131935959) (z := 3228978638)
    ⟨mem3131935959,mem3228978638,by decide⟩ (Or.inl ⟨rfl,force3228978638⟩) (scr97042679 checkedRows)

lemma at1576773152 : reads 2188933758 1576773152 ∧ C A 1576773152 = 1 :=
  edge_unique (h := 1576773152) (a := 2188933758) (z := 278922509)
    ⟨mem2188933758,mem278922509,by decide⟩ (Or.inl ⟨rfl,force278922509⟩) (scr1576773152 checkedRows)

lemma at389382512 : reads 3104715213 389382512 ∧ C A 389382512 = 1 :=
  edge_unique (h := 389382512) (a := 3104715213) (z := 7313324)
    ⟨mem3104715213,mem7313324,by decide⟩ (Or.inl ⟨rfl,force7313324⟩) (scr389382512 checkedRows)

lemma at189825317 : reads 3311913903 189825317 ∧ C A 189825317 = 1 :=
  edge_unique (h := 189825317) (a := 3311913903) (z := 14954819)
    ⟨mem3311913903,mem14954819,by decide⟩ (Or.inl ⟨rfl,force14954819⟩) (scr189825317 checkedRows)

end JDN
end
