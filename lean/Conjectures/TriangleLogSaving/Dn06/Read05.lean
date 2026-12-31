import Conjectures.TriangleLogSaving.Dn06.Decode
import Conjectures.TriangleLogSaving.Dn06.Test05
import Conjectures.TriangleLogSaving.Dn06.Prime05
import Conjectures.TriangleLogSaving.Dn06.Prime06
import Conjectures.TriangleLogSaving.Dn06.Prime07
import Conjectures.TriangleLogSaving.Dn06.Prime09
import Conjectures.TriangleLogSaving.Dn06.Prime12
import Conjectures.TriangleLogSaving.Dn06.Prime14
import Conjectures.TriangleLogSaving.Dn06.Prime16
import Conjectures.TriangleLogSaving.Dn06.Prime20
import Conjectures.TriangleLogSaving.Dn06.Prime23
import Conjectures.TriangleLogSaving.Dn06.Prime24

open Finset DN03
open scoped Classical
noncomputable section
namespace JDN

lemma at365092921 : reads 3375163584 365092921 :=
  edge_other (h := 365092921) (a := 3010070663) (z := 3375163584)
    ⟨mem3010070663,mem3375163584,by decide⟩ (Or.inr ⟨rfl,force3010070663⟩) (scr365092921 checkedRows) (v := 585419214) (by decide) force220326293 force585419214

lemma at438400451 : reads 248669423 438400451 ∧ C A 438400451 = 1 :=
  edge_unique (h := 438400451) (a := 3297053373) (z := 248669423)
    ⟨mem3297053373,mem248669423,by decide⟩ (Or.inr ⟨rfl,force3297053373⟩) (scr438400451 checkedRows)

lemma at15988559 : reads 3068664744 15988559 ∧ C A 15988559 = 1 :=
  edge_unique (h := 15988559) (a := 3068664744) (z := 3084653303)
    ⟨mem3068664744,mem3084653303,by decide⟩ (Or.inl ⟨rfl,force3084653303⟩) (scr15988559 checkedRows)

lemma at1131035284 : reads 2146721189 1131035284 ∧ C A 1131035284 = 1 :=
  edge_unique (h := 1131035284) (a := 2146721189) (z := 3277756473)
    ⟨mem2146721189,mem3277756473,by decide⟩ (Or.inl ⟨rfl,force3277756473⟩) (scr1131035284 checkedRows)

lemma at391972862 : reads 3164091663 391972862 ∧ C A 391972862 = 1 :=
  edge_unique (h := 391972862) (a := 3164091663) (z := 69280124)
    ⟨mem3164091663,mem69280124,by decide⟩ (Or.inl ⟨rfl,force69280124⟩) (scr391972862 checkedRows)

lemma at236020352 : reads 128714429 236020352 ∧ C A 236020352 = 1 :=
  edge_unique (h := 236020352) (a := 3379478478) (z := 128714429)
    ⟨mem3379478478,mem128714429,by decide⟩ (Or.inr ⟨rfl,force3379478478⟩) (scr236020352 checkedRows)

end JDN
end
