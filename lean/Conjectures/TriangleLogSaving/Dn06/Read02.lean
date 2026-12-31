import Conjectures.TriangleLogSaving.Dn06.Decode
import Conjectures.TriangleLogSaving.Dn06.Test02
import Conjectures.TriangleLogSaving.Dn06.Prime01
import Conjectures.TriangleLogSaving.Dn06.Prime02
import Conjectures.TriangleLogSaving.Dn06.Prime08
import Conjectures.TriangleLogSaving.Dn06.Prime11
import Conjectures.TriangleLogSaving.Dn06.Prime13
import Conjectures.TriangleLogSaving.Dn06.Prime15
import Conjectures.TriangleLogSaving.Dn06.Prime16
import Conjectures.TriangleLogSaving.Dn06.Prime19
import Conjectures.TriangleLogSaving.Dn06.Prime20

open Finset DN03
open scoped Classical
noncomputable section
namespace JDN

lemma at359419189 : reads 2781109739 359419189 :=
  edge_other (h := 359419189) (a := 2781109739) (z := 3140528928)
    ⟨mem2781109739,mem3140528928,by decide⟩ (Or.inl ⟨rfl,force3140528928⟩) (scr359419189 checkedRows) (v := 1725799983) (by decide) force1366380794 force1725799983

lemma at900114221 : reads 3260450529 900114221 ∧ C A 900114221 = 1 :=
  edge_unique (h := 900114221) (a := 3260450529) (z := 673780349)
    ⟨mem3260450529,mem673780349,by decide⟩ (Or.inl ⟨rfl,force673780349⟩) (scr900114221 checkedRows)

lemma at273705139 : reads 3026398274 273705139 ∧ C A 273705139 = 1 :=
  edge_unique (h := 273705139) (a := 3026398274) (z := 3300103413)
    ⟨mem3026398274,mem3300103413,by decide⟩ (Or.inl ⟨rfl,force3300103413⟩) (scr273705139 checkedRows)

lemma at39537226 : reads 3131935959 39537226 ∧ C A 39537226 = 1 :=
  edge_unique (h := 39537226) (a := 3092398733) (z := 3131935959)
    ⟨mem3092398733,mem3131935959,by decide⟩ (Or.inr ⟨rfl,force3092398733⟩) (scr39537226 checkedRows)

lemma at403548272 : reads 3104715213 403548272 ∧ C A 403548272 = 1 :=
  edge_unique (h := 403548272) (a := 3104715213) (z := 21479084)
    ⟨mem3104715213,mem21479084,by decide⟩ (Or.inl ⟨rfl,force21479084⟩) (scr403548272 checkedRows)

lemma at242537492 : reads 3251560233 242537492 ∧ C A 242537492 = 1 :=
  edge_unique (h := 242537492) (a := 3251560233) (z := 7313324)
    ⟨mem3251560233,mem7313324,by decide⟩ (Or.inl ⟨rfl,force7313324⟩) (scr242537492 checkedRows)

end JDN
end
