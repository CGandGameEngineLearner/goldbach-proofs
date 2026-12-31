import Conjectures.TriangleLogSaving.Dn06.Decode
import Conjectures.TriangleLogSaving.Dn06.Test09
import Conjectures.TriangleLogSaving.Dn06.Prime03
import Conjectures.TriangleLogSaving.Dn06.Prime06
import Conjectures.TriangleLogSaving.Dn06.Prime08
import Conjectures.TriangleLogSaving.Dn06.Prime11
import Conjectures.TriangleLogSaving.Dn06.Prime13
import Conjectures.TriangleLogSaving.Dn06.Prime16
import Conjectures.TriangleLogSaving.Dn06.Prime17
import Conjectures.TriangleLogSaving.Dn06.Prime18
import Conjectures.TriangleLogSaving.Dn06.Prime21
import Conjectures.TriangleLogSaving.Dn06.Prime23
import Conjectures.TriangleLogSaving.Dn06.Prime24

open Finset DN03
open scoped Classical
noncomputable section
namespace JDN

lemma at189249946 : reads 3375163584 189249946 :=
  edge_other (h := 189249946) (a := 3185913638) (z := 3375163584)
    ⟨mem3185913638,mem3375163584,by decide⟩ (Or.inr ⟨rfl,force3185913638⟩) (scr189249946 checkedRows) (v := 1798383864) (by decide) force1609133918 force1798383864

lemma at115621789 : reads 3197595809 115621789 ∧ C A 115621789 = 1 :=
  edge_unique (h := 115621789) (a := 3197595809) (z := 3313217598)
    ⟨mem3197595809,mem3313217598,by decide⟩ (Or.inl ⟨rfl,force3313217598⟩) (scr115621789 checkedRows)

lemma at17595416 : reads 3026398274 17595416 ∧ C A 17595416 = 1 :=
  edge_unique (h := 17595416) (a := 3008802858) (z := 3026398274)
    ⟨mem3008802858,mem3026398274,by decide⟩ (Or.inr ⟨rfl,force3008802858⟩) (scr17595416 checkedRows)

lemma at1173228692 : reads 1044418559 1173228692 ∧ C A 1173228692 = 1 :=
  edge_unique (h := 1173228692) (a := 3357974268) (z := 1044418559)
    ⟨mem3357974268,mem1044418559,by decide⟩ (Or.inr ⟨rfl,force3357974268⟩) (scr1173228692 checkedRows)

lemma at366875867 : reads 3164091663 366875867 ∧ C A 366875867 = 1 :=
  edge_unique (h := 366875867) (a := 3164091663) (z := 44183129)
    ⟨mem3164091663,mem44183129,by decide⟩ (Or.inl ⟨rfl,force44183129⟩) (scr366875867 checkedRows)

lemma at227091257 : reads 128714429 227091257 ∧ C A 227091257 = 1 :=
  edge_unique (h := 227091257) (a := 3388407573) (z := 128714429)
    ⟨mem3388407573,mem128714429,by decide⟩ (Or.inr ⟨rfl,force3388407573⟩) (scr227091257 checkedRows)

end JDN
end
