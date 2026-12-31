import Conjectures.TriangleLogSaving.Dn06.Decode
import Conjectures.TriangleLogSaving.Dn06.Test10
import Conjectures.TriangleLogSaving.Dn06.Prime02
import Conjectures.TriangleLogSaving.Dn06.Prime03
import Conjectures.TriangleLogSaving.Dn06.Prime04
import Conjectures.TriangleLogSaving.Dn06.Prime06
import Conjectures.TriangleLogSaving.Dn06.Prime08
import Conjectures.TriangleLogSaving.Dn06.Prime09
import Conjectures.TriangleLogSaving.Dn06.Prime10
import Conjectures.TriangleLogSaving.Dn06.Prime11
import Conjectures.TriangleLogSaving.Dn06.Prime17
import Conjectures.TriangleLogSaving.Dn06.Prime18
import Conjectures.TriangleLogSaving.Dn06.Prime22
import Conjectures.TriangleLogSaving.Dn06.Prime24

open Finset DN03
open scoped Classical
noncomputable section
namespace JDN

lemma at351549391 : reads 3197595809 351549391 ∧ C A 351549391 = 1 :=
  edge_unique (h := 351549391) (a := 3197595809) (z := 62360799)
    ⟨mem3197595809,mem62360799,by decide⟩ (Or.inl ⟨rfl,force62360799⟩) (scr351549391 checkedRows)

lemma at973985624 : reads 1993661154 973985624 ∧ C A 973985624 = 1 :=
  edge_unique (h := 973985624) (a := 1993661154) (z := 2967646778)
    ⟨mem1993661154,mem2967646778,by decide⟩ (Or.inl ⟨rfl,force2967646778⟩) (scr973985624 checkedRows)

lemma at1231105214 : reads 1993661154 1231105214 ∧ C A 1231105214 = 1 :=
  edge_unique (h := 1231105214) (a := 1993661154) (z := 3224766368)
    ⟨mem1993661154,mem3224766368,by decide⟩ (Or.inl ⟨rfl,force3224766368⟩) (scr1231105214 checkedRows)

lemma at1457283362 : reads 2188933758 1457283362 ∧ C A 1457283362 = 1 :=
  edge_unique (h := 1457283362) (a := 2188933758) (z := 159432719)
    ⟨mem2188933758,mem159432719,by decide⟩ (Or.inl ⟨rfl,force159432719⟩) (scr1457283362 checkedRows)

lemma at793432382 : reads 688250399 793432382 ∧ C A 793432382 = 1 :=
  edge_unique (h := 793432382) (a := 3381602418) (z := 688250399)
    ⟨mem3381602418,mem688250399,by decide⟩ (Or.inr ⟨rfl,force3381602418⟩) (scr793432382 checkedRows)

lemma at307135342 : reads 3191292143 307135342 ∧ C A 307135342 = 1 :=
  edge_unique (h := 307135342) (a := 3191292143) (z := 11643084)
    ⟨mem3191292143,mem11643084,by decide⟩ (Or.inl ⟨rfl,force11643084⟩) (scr307135342 checkedRows)

lemma at172172092 : reads 3348382343 172172092 ∧ C A 172172092 = 1 :=
  edge_unique (h := 172172092) (a := 3348382343) (z := 33770034)
    ⟨mem3348382343,mem33770034,by decide⟩ (Or.inl ⟨rfl,force33770034⟩) (scr172172092 checkedRows)

end JDN
end
