import Conjectures.TriangleLogSaving.Dn06.Decode
import Conjectures.TriangleLogSaving.Dn06.Test03
import Conjectures.TriangleLogSaving.Dn06.Prime01
import Conjectures.TriangleLogSaving.Dn06.Prime06
import Conjectures.TriangleLogSaving.Dn06.Prime08
import Conjectures.TriangleLogSaving.Dn06.Prime09
import Conjectures.TriangleLogSaving.Dn06.Prime12
import Conjectures.TriangleLogSaving.Dn06.Prime13
import Conjectures.TriangleLogSaving.Dn06.Prime15
import Conjectures.TriangleLogSaving.Dn06.Prime18
import Conjectures.TriangleLogSaving.Dn06.Prime22

open Finset DN03
open scoped Classical
noncomputable section
namespace JDN

lemma at1534022311 : reads 3125554089 1534022311 ∧ C A 1534022311 = 1 :=
  edge_unique (h := 1534022311) (a := 1591531778) (z := 3125554089)
    ⟨mem1591531778,mem3125554089,by decide⟩ (Or.inr ⟨rfl,force1591531778⟩) (scr1534022311 checkedRows)

lemma at1029075869 : reads 1993661154 1029075869 ∧ C A 1029075869 = 1 :=
  edge_unique (h := 1029075869) (a := 1993661154) (z := 3022737023)
    ⟨mem1993661154,mem3022737023,by decide⟩ (Or.inl ⟨rfl,force3022737023⟩) (scr1029075869 checkedRows)

lemma at1477763657 : reads 1044418559 1477763657 ∧ C A 1477763657 = 1 :=
  edge_unique (h := 1477763657) (a := 3053439303) (z := 1044418559)
    ⟨mem3053439303,mem1044418559,by decide⟩ (Or.inr ⟨rfl,force3053439303⟩) (scr1477763657 checkedRows)

lemma at1095074359 : reads 2146721189 1095074359 ∧ C A 1095074359 = 1 :=
  edge_unique (h := 1095074359) (a := 2146721189) (z := 3241795548)
    ⟨mem2146721189,mem3241795548,by decide⟩ (Or.inl ⟨rfl,force3241795548⟩) (scr1095074359 checkedRows)

lemma at585427697 : reads 3104715213 585427697 ∧ C A 585427697 = 1 :=
  edge_unique (h := 585427697) (a := 3104715213) (z := 203358509)
    ⟨mem3104715213,mem203358509,by decide⟩ (Or.inl ⟨rfl,force203358509⟩) (scr585427697 checkedRows)

lemma at146425352 : reads 3349562388 146425352 ∧ C A 146425352 = 1 :=
  edge_unique (h := 146425352) (a := 3349562388) (z := 9203339)
    ⟨mem3349562388,mem9203339,by decide⟩ (Or.inl ⟨rfl,force9203339⟩) (scr146425352 checkedRows)

end JDN
end
