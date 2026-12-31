import Conjectures.TriangleLogSaving.Dn06.Decode
import Conjectures.TriangleLogSaving.Dn06.Test07
import Conjectures.TriangleLogSaving.Dn06.Prime04
import Conjectures.TriangleLogSaving.Dn06.Prime06
import Conjectures.TriangleLogSaving.Dn06.Prime08
import Conjectures.TriangleLogSaving.Dn06.Prime09
import Conjectures.TriangleLogSaving.Dn06.Prime10
import Conjectures.TriangleLogSaving.Dn06.Prime13
import Conjectures.TriangleLogSaving.Dn06.Prime14
import Conjectures.TriangleLogSaving.Dn06.Prime15
import Conjectures.TriangleLogSaving.Dn06.Prime22

open Finset DN03
open scoped Classical
noncomputable section
namespace JDN

lemma at45232051 : reads 3112563834 45232051 ∧ C A 45232051 = 1 :=
  edge_unique (h := 45232051) (a := 3067331783) (z := 3112563834)
    ⟨mem3067331783,mem3112563834,by decide⟩ (Or.inr ⟨rfl,force3067331783⟩) (scr45232051 checkedRows)

lemma at1503315785 : reads 3125554089 1503315785 ∧ C A 1503315785 = 1 :=
  edge_unique (h := 1503315785) (a := 3125554089) (z := 1142085473)
    ⟨mem3125554089,mem1142085473,by decide⟩ (Or.inl ⟨rfl,force1142085473⟩) (scr1503315785 checkedRows)

lemma at21571201 : reads 3068664744 21571201 ∧ C A 21571201 = 1 :=
  edge_unique (h := 21571201) (a := 3047093543) (z := 3068664744)
    ⟨mem3047093543,mem3068664744,by decide⟩ (Or.inr ⟨rfl,force3047093543⟩) (scr21571201 checkedRows)

lemma at1473278957 : reads 2188933758 1473278957 ∧ C A 1473278957 = 1 :=
  edge_unique (h := 1473278957) (a := 2188933758) (z := 175428314)
    ⟨mem2188933758,mem175428314,by decide⟩ (Or.inl ⟨rfl,force175428314⟩) (scr1473278957 checkedRows)

lemma at842554322 : reads 688250399 842554322 ∧ C A 842554322 = 1 :=
  edge_unique (h := 842554322) (a := 3332480478) (z := 688250399)
    ⟨mem3332480478,mem688250399,by decide⟩ (Or.inr ⟨rfl,force3332480478⟩) (scr842554322 checkedRows)

lemma at269644712 : reads 128714429 269644712 ∧ C A 269644712 = 1 :=
  edge_unique (h := 269644712) (a := 3345854118) (z := 128714429)
    ⟨mem3345854118,mem128714429,by decide⟩ (Or.inr ⟨rfl,force3345854118⟩) (scr269644712 checkedRows)

lemma at196530937 : reads 3348382343 196530937 ∧ C A 196530937 = 1 :=
  edge_unique (h := 196530937) (a := 3348382343) (z := 58128879)
    ⟨mem3348382343,mem58128879,by decide⟩ (Or.inl ⟨rfl,force58128879⟩) (scr196530937 checkedRows)

end JDN
end
