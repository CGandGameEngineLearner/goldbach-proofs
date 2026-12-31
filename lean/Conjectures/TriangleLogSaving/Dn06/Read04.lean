import Conjectures.TriangleLogSaving.Dn06.Decode
import Conjectures.TriangleLogSaving.Dn06.Test04
import Conjectures.TriangleLogSaving.Dn06.Prime00
import Conjectures.TriangleLogSaving.Dn06.Prime02
import Conjectures.TriangleLogSaving.Dn06.Prime03
import Conjectures.TriangleLogSaving.Dn06.Prime07
import Conjectures.TriangleLogSaving.Dn06.Prime10
import Conjectures.TriangleLogSaving.Dn06.Prime12
import Conjectures.TriangleLogSaving.Dn06.Prime14
import Conjectures.TriangleLogSaving.Dn06.Prime15
import Conjectures.TriangleLogSaving.Dn06.Prime17
import Conjectures.TriangleLogSaving.Dn06.Prime21
import Conjectures.TriangleLogSaving.Dn06.Prime22
import Conjectures.TriangleLogSaving.Dn06.Prime23

open Finset DN03
open scoped Classical
noncomputable section
namespace JDN

lemma at890345431 : reads 3125554089 890345431 ∧ C A 890345431 = 1 :=
  edge_unique (h := 890345431) (a := 2235208658) (z := 3125554089)
    ⟨mem2235208658,mem3125554089,by decide⟩ (Or.inr ⟨rfl,force2235208658⟩) (scr890345431 checkedRows)

lemma at380187296 : reads 248669423 380187296 ∧ C A 380187296 = 1 :=
  edge_unique (h := 380187296) (a := 3355266528) (z := 248669423)
    ⟨mem3355266528,mem248669423,by decide⟩ (Or.inr ⟨rfl,force3355266528⟩) (scr380187296 checkedRows)

lemma at120410954 : reads 3068664744 120410954 ∧ C A 120410954 = 1 :=
  edge_unique (h := 120410954) (a := 3068664744) (z := 3189075698)
    ⟨mem3068664744,mem3189075698,by decide⟩ (Or.inl ⟨rfl,force3189075698⟩) (scr120410954 checkedRows)

lemma at511450022 : reads 3017106918 511450022 ∧ C A 511450022 = 1 :=
  edge_unique (h := 511450022) (a := 3017106918) (z := 41772539)
    ⟨mem3017106918,mem41772539,by decide⟩ (Or.inl ⟨rfl,force41772539⟩) (scr511450022 checkedRows)

lemma at472912502 : reads 3017106918 472912502 ∧ C A 472912502 = 1 :=
  edge_unique (h := 472912502) (a := 3017106918) (z := 3235019)
    ⟨mem3017106918,mem3235019,by decide⟩ (Or.inl ⟨rfl,force3235019⟩) (scr472912502 checkedRows)

lemma at175884782 : reads 3311913903 175884782 ∧ C A 175884782 = 1 :=
  edge_unique (h := 175884782) (a := 3311913903) (z := 1014284)
    ⟨mem3311913903,mem1014284,by decide⟩ (Or.inl ⟨rfl,force1014284⟩) (scr175884782 checkedRows)

lemma at148865097 : reads 3349562388 148865097 ∧ C A 148865097 = 1 :=
  edge_unique (h := 148865097) (a := 3349562388) (z := 11643084)
    ⟨mem3349562388,mem11643084,by decide⟩ (Or.inl ⟨rfl,force11643084⟩) (scr148865097 checkedRows)

end JDN
end
