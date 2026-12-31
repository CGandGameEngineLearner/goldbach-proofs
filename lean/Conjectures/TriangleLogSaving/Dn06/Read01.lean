import Conjectures.TriangleLogSaving.Dn06.Decode
import Conjectures.TriangleLogSaving.Dn06.Test01
import Conjectures.TriangleLogSaving.Dn06.Prime01
import Conjectures.TriangleLogSaving.Dn06.Prime05
import Conjectures.TriangleLogSaving.Dn06.Prime10
import Conjectures.TriangleLogSaving.Dn06.Prime12
import Conjectures.TriangleLogSaving.Dn06.Prime13
import Conjectures.TriangleLogSaving.Dn06.Prime16
import Conjectures.TriangleLogSaving.Dn06.Prime17
import Conjectures.TriangleLogSaving.Dn06.Prime19
import Conjectures.TriangleLogSaving.Dn06.Prime23

open Finset DN03
open scoped Classical
noncomputable section
namespace JDN

lemma at974775631 : reads 3375163584 974775631 :=
  edge_other (h := 974775631) (a := 2400387953) (z := 3375163584)
    ⟨mem2400387953,mem3375163584,by decide⟩ (Or.inr ⟨rfl,force2400387953⟩) (scr974775631 checkedRows) (v := 1991857494) (by decide) force1017081863 force1991857494

lemma at309322691 : reads 3260450529 309322691 ∧ C A 309322691 = 1 :=
  edge_unique (h := 309322691) (a := 3260450529) (z := 82988819)
    ⟨mem3260450529,mem82988819,by decide⟩ (Or.inl ⟨rfl,force82988819⟩) (scr309322691 checkedRows)

lemma at81881836 : reads 3131935959 81881836 ∧ C A 81881836 = 1 :=
  edge_unique (h := 81881836) (a := 3050054123) (z := 3131935959)
    ⟨mem3050054123,mem3131935959,by decide⟩ (Or.inr ⟨rfl,force3050054123⟩) (scr81881836 checkedRows)

lemma at552917042 : reads 3017106918 552917042 ∧ C A 552917042 = 1 :=
  edge_unique (h := 552917042) (a := 3017106918) (z := 83239559)
    ⟨mem3017106918,mem83239559,by decide⟩ (Or.inl ⟨rfl,force83239559⟩) (scr552917042 checkedRows)

lemma at444766757 : reads 3164091663 444766757 ∧ C A 444766757 = 1 :=
  edge_unique (h := 444766757) (a := 3164091663) (z := 122074019)
    ⟨mem3164091663,mem122074019,by decide⟩ (Or.inl ⟨rfl,force122074019⟩) (scr444766757 checkedRows)

lemma at302664127 : reads 3191292143 302664127 ∧ C A 302664127 = 1 :=
  edge_unique (h := 302664127) (a := 3191292143) (z := 7171869)
    ⟨mem3191292143,mem7171869,by decide⟩ (Or.inl ⟨rfl,force7171869⟩) (scr302664127 checkedRows)

end JDN
end
