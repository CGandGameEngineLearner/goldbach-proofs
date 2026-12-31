import Conjectures.TriangleLogSaving.Dn06.Decode
import Conjectures.TriangleLogSaving.Dn06.Test11
import Conjectures.TriangleLogSaving.Dn06.Prime01
import Conjectures.TriangleLogSaving.Dn06.Prime04
import Conjectures.TriangleLogSaving.Dn06.Prime07
import Conjectures.TriangleLogSaving.Dn06.Prime08
import Conjectures.TriangleLogSaving.Dn06.Prime11
import Conjectures.TriangleLogSaving.Dn06.Prime17
import Conjectures.TriangleLogSaving.Dn06.Prime19
import Conjectures.TriangleLogSaving.Dn06.Prime21

open Finset DN03
open scoped Classical
noncomputable section
namespace JDN

lemma at828328066 : reads 3327801659 828328066 ∧ C A 828328066 = 1 :=
  edge_unique (h := 828328066) (a := 3327801659) (z := 669345324)
    ⟨mem3327801659,mem669345324,by decide⟩ (Or.inl ⟨rfl,force669345324⟩) (scr828328066 checkedRows)

lemma at818945441 : reads 3260450529 818945441 ∧ C A 818945441 = 1 :=
  edge_unique (h := 818945441) (a := 3260450529) (z := 592611569)
    ⟨mem3260450529,mem592611569,by decide⟩ (Or.inl ⟨rfl,force592611569⟩) (scr818945441 checkedRows)

lemma at394053754 : reads 2781109739 394053754 ∧ C A 394053754 = 1 :=
  edge_unique (h := 394053754) (a := 2781109739) (z := 3175163493)
    ⟨mem2781109739,mem3175163493,by decide⟩ (Or.inl ⟨rfl,force3175163493⟩) (scr394053754 checkedRows)

lemma at1269715082 : reads 1044418559 1269715082 ∧ C A 1269715082 = 1 :=
  edge_unique (h := 1269715082) (a := 3261487878) (z := 1044418559)
    ⟨mem3261487878,mem1044418559,by decide⟩ (Or.inr ⟨rfl,force3261487878⟩) (scr1269715082 checkedRows)

lemma at305754067 : reads 3191292143 305754067 ∧ C A 305754067 = 1 :=
  edge_unique (h := 305754067) (a := 3191292143) (z := 10261809)
    ⟨mem3191292143,mem10261809,by decide⟩ (Or.inl ⟨rfl,force10261809⟩) (scr305754067 checkedRows)

lemma at232463087 : reads 3311913903 232463087 ∧ C A 232463087 = 1 :=
  edge_unique (h := 232463087) (a := 3311913903) (z := 57592589)
    ⟨mem3311913903,mem57592589,by decide⟩ (Or.inl ⟨rfl,force57592589⟩) (scr232463087 checkedRows)

end JDN
end
