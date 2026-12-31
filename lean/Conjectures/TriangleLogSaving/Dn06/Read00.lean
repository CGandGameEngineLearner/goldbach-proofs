import Conjectures.TriangleLogSaving.Dn06.Decode
import Conjectures.TriangleLogSaving.Dn06.Test00
import Conjectures.TriangleLogSaving.Dn06.Prime00
import Conjectures.TriangleLogSaving.Dn06.Prime07
import Conjectures.TriangleLogSaving.Dn06.Prime08
import Conjectures.TriangleLogSaving.Dn06.Prime13
import Conjectures.TriangleLogSaving.Dn06.Prime14
import Conjectures.TriangleLogSaving.Dn06.Prime15
import Conjectures.TriangleLogSaving.Dn06.Prime16
import Conjectures.TriangleLogSaving.Dn06.Prime19
import Conjectures.TriangleLogSaving.Dn06.Prime22
import Conjectures.TriangleLogSaving.Dn06.Prime24

open Finset DN03
open scoped Classical
noncomputable section
namespace JDN

lemma at48038294 : reads 3112563834 48038294 :=
  edge_other (h := 48038294) (a := 3112563834) (z := 3160602128)
    ⟨mem3112563834,mem3160602128,by decide⟩ (Or.inl ⟨rfl,force3160602128⟩) (scr48038294 checkedRows) (v := 265449098) (by decide) force217410804 force265449098

lemma at670711586 : reads 248669423 670711586 ∧ C A 670711586 = 1 :=
  edge_unique (h := 670711586) (a := 3064742238) (z := 248669423)
    ⟨mem3064742238,mem248669423,by decide⟩ (Or.inr ⟨rfl,force3064742238⟩) (scr670711586 checkedRows)

lemma at221735704 : reads 3026398274 221735704 ∧ C A 221735704 = 1 :=
  edge_unique (h := 221735704) (a := 3026398274) (z := 3248133978)
    ⟨mem3026398274,mem3248133978,by decide⟩ (Or.inl ⟨rfl,force3248133978⟩) (scr221735704 checkedRows)

lemma at797284517 : reads 688250399 797284517 ∧ C A 797284517 = 1 :=
  edge_unique (h := 797284517) (a := 3377750283) (z := 688250399)
    ⟨mem3377750283,mem688250399,by decide⟩ (Or.inr ⟨rfl,force3377750283⟩) (scr797284517 checkedRows)

lemma at242208212 : reads 3251560233 242208212 ∧ C A 242208212 = 1 :=
  edge_unique (h := 242208212) (a := 3251560233) (z := 6984044)
    ⟨mem3251560233,mem6984044,by decide⟩ (Or.inl ⟨rfl,force6984044⟩) (scr242208212 checkedRows)

lemma at143410492 : reads 3348382343 143410492 ∧ C A 143410492 = 1 :=
  edge_unique (h := 143410492) (a := 3348382343) (z := 5008434)
    ⟨mem3348382343,mem5008434,by decide⟩ (Or.inl ⟨rfl,force5008434⟩) (scr143410492 checkedRows)

end JDN
end
