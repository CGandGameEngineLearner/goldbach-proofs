import Conjectures.TriangleLogSaving.Dn06.ColumnSpec

open Finset DN03
open scoped Classical
noncomputable section
namespace JDN


private lemma pr04p5009 : Nat.Prime 5009 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,313]}])

private lemma pr04p5179 : Nat.Prime 5179 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,863]}])

private lemma pr04p5939 : Nat.Prime 5939 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,2969]},
    .lucas {root := 3, primeFactors := [2,7,53]}])

private lemma pr04p9631 : Nat.Prime 9631 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,107]}])

private lemma pr04p2891281 : Nat.Prime 2891281 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,5,7,1721]},
    .lucas {root := 3, primeFactors := [2,5,43]}])

private lemma pr04p3512851 : Nat.Prime 3512851 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,11,2129]},
    .lucas {root := 3, primeFactors := [2,7,19]}])

private lemma pr04p6721367 : Nat.Prime 6721367 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3360683]},
    .lucas {root := 2, primeFactors := [2,13,19,6803]},
    .lucas {root := 2, primeFactors := [2,19,179]}])

private lemma pr04p6949697 : Nat.Prime 6949697 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,13,8353]},
    .lucas {root := 5, primeFactors := [2,3,29]}])

private lemma pr04p20863894669 : Nat.Prime 20863894669 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,113,15386353]},
    .lucas {root := 23, primeFactors := [2,3,19,16871]},
    .lucas {root := 17, primeFactors := [2,5,7,241]}])

private lemma pr04p20872358509 : Nat.Prime 20872358509 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,997,1744597]},
    .lucas {root := 2, primeFactors := [2,3,7,23,43]}])

private lemma pr04p27836390891 : Nat.Prime 27836390891 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,7,11,5164451]},
    .lucas {root := 2, primeFactors := [2,5,103289]},
    .lucas {root := 3, primeFactors := [2,12911]},
    .lucas {root := 23, primeFactors := [2,5,1291]},
    .lucas {root := 2, primeFactors := [2,3,5,43]}])

private lemma pr04p27837463471 : Nat.Prime 27837463471 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,107,1277,6791]},
    .lucas {root := 2, primeFactors := [2,11,29]},
    .lucas {root := 7, primeFactors := [2,5,7,97]}])

private lemma pr04p34819496113 : Nat.Prime 34819496113 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,31,2657,8807]},
    .lucas {root := 3, primeFactors := [2,83]},
    .lucas {root := 5, primeFactors := [2,7,17,37]}])

private lemma pr04p48171051527 : Nat.Prime 48171051527 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,13,1852732751]},
    .lucas {root := 19, primeFactors := [2,5,11,19,59,601]}])

private lemma pr04p48179515367 : Nat.Prime 48179515367 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,1201,20058083]},
    .lucas {root := 11, primeFactors := [2,3,5]},
    .lucas {root := 2, primeFactors := [2,11,29,149,211]}])

private lemma pr04p48180587947 : Nat.Prime 48180587947 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,6619,1213189]},
    .lucas {root := 2, primeFactors := [2,3,1103]},
    .lucas {root := 5, primeFactors := [2,19,29]},
    .lucas {root := 2, primeFactors := [2,3,17,19,313]}])

private lemma pr04p55144620329 : Nat.Prime 55144620329 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,7,29,37,83,11057]},
    .lucas {root := 3, primeFactors := [2,691]}])

private lemma pr04p55153084169 : Nat.Prime 55153084169 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,13,4513,16787]},
    .lucas {root := 7, primeFactors := [2,3,47]},
    .lucas {root := 2, primeFactors := [2,7,11,109]}])

private lemma pr04p55154156749 : Nat.Prime 55154156749 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,4596179729]},
    .lucas {root := 3, primeFactors := [2,7,41037319]},
    .lucas {root := 7, primeFactors := [2,3,7,325693]},
    .lucas {root := 2, primeFactors := [2,3,83,109]}])

private lemma pr04p62118189131 : Nat.Prime 62118189131 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,6211818913]},
    .lucas {root := 5, primeFactors := [2,3,13,4977419]},
    .lucas {root := 2, primeFactors := [2,2488709]},
    .lucas {root := 2, primeFactors := [2,622177]},
    .lucas {root := 11, primeFactors := [2,3,6481]},
    .lucas {root := 7, primeFactors := [2,3,5]}])

private lemma pr04p62126652971 : Nat.Prime 62126652971 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,6212665297]},
    .lucas {root := 5, primeFactors := [2,3,19,47,48313]},
    .lucas {root := 5, primeFactors := [2,3,11,61]}])

private lemma pr04p62127725551 : Nat.Prime 62127725551 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,11,191,197137]},
    .lucas {root := 7, primeFactors := [2,3,37]}])

lemma mem57592589 : 57592589 ∈ A := by
  refine prColumn 57592589 5939 0 5179 (by decide) ?_ ?_ ?_
  · exact prTwo (by decide) (by decide) pr04p62127725551 pr04p5939 pr04p3512851
  · exact prZero (by decide) pr04p55154156749 pr04p27836390891
  · exact prTwo (by decide) (by decide) pr04p48180587947 pr04p5179 pr04p6721367

lemma mem58128879 : 58128879 ∈ A := by
  refine prColumn 58128879 0 0 5009 (by decide) ?_ ?_ ?_
  · exact prZero (by decide) pr04p62126652971 pr04p20863894669
  · exact prZero (by decide) pr04p55153084169 pr04p27837463471
  · exact prTwo (by decide) (by decide) pr04p48179515367 pr04p5009 pr04p6949697

lemma mem62360799 : 62360799 ∈ A := by
  refine prColumn 62360799 0 9631 0 (by decide) ?_ ?_ ?_
  · exact prZero (by decide) pr04p62118189131 pr04p20872358509
  · exact prTwo (by decide) (by decide) pr04p55144620329 pr04p9631 pr04p2891281
  · exact prZero (by decide) pr04p48171051527 pr04p34819496113

end JDN
end
