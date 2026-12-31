import Conjectures.TriangleLogSaving.Dn06.ColumnSpec

open Finset DN03
open scoped Classical
noncomputable section
namespace JDN


private lemma pr17p4397 : Nat.Prime 4397 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,157]}])

private lemma pr17p5591 : Nat.Prime 5591 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,5,13,43]}])

private lemma pr17p5839 : Nat.Prime 5839 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,7,139]}])

private lemma pr17p13457 : Nat.Prime 13457 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,29]}])

private lemma pr17p62683 : Nat.Prime 62683 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,31,337]}])

private lemma pr17p104831 : Nat.Prime 104831 := by
  primality (cert := .witnesses [.lucas {root := 22, primeFactors := [2,5,11,953]}])

private lemma pr17p325219 : Nat.Prime 325219 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,67,809]}])

private lemma pr17p543553 : Nat.Prime 543553 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,19,149]}])

private lemma pr17p3050093 : Nat.Prime 3050093 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,491,1553]},
    .lucas {root := 3, primeFactors := [2,97]}])

private lemma pr17p4850557 : Nat.Prime 4850557 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,404213]},
    .lucas {root := 2, primeFactors := [2,139,727]}])

private lemma pr17p5839931 : Nat.Prime 5839931 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,23,25391]},
    .lucas {root := 7, primeFactors := [2,5,2539]},
    .lucas {root := 2, primeFactors := [2,3,47]}])

private lemma pr17p9342133 : Nat.Prime 9342133 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,778511]},
    .lucas {root := 13, primeFactors := [2,5,127,613]}])

private lemma pr17p27097963897 : Nat.Prime 27097963897 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,1129081829]},
    .lucas {root := 2, primeFactors := [2,7,101,157,2543]},
    .lucas {root := 5, primeFactors := [2,31,41]}])

private lemma pr17p27125788307 : Nat.Prime 27125788307 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,199,5879,11593]},
    .lucas {root := 11, primeFactors := [2,2939]},
    .lucas {root := 2, primeFactors := [2,13,113]},
    .lucas {root := 5, primeFactors := [2,3,7,23]}])

private lemma pr17p27130221197 : Nat.Prime 27130221197 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13,8999,57977]},
    .lucas {root := 7, primeFactors := [2,11,409]},
    .lucas {root := 3, primeFactors := [2,7247]},
    .lucas {root := 5, primeFactors := [2,3623]},
    .lucas {root := 5, primeFactors := [2,1811]},
    .lucas {root := 6, primeFactors := [2,5,181]}])

private lemma pr17p34103789999 : Nat.Prime 34103789999 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,17,31,37,239,3659]},
    .lucas {root := 2, primeFactors := [2,31,59]}])

private lemma pr17p41066601791 : Nat.Prime 41066601791 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,5,31,132472909]},
    .lucas {root := 2, primeFactors := [2,3,17,8017]},
    .lucas {root := 5, primeFactors := [2,3,167]}])

private lemma pr17p41072925911 : Nat.Prime 41072925911 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,5,29,2081,68059]},
    .lucas {root := 3, primeFactors := [2,5,13]},
    .lucas {root := 2, primeFactors := [2,3,19,199]}])

private lemma pr17p41913188839 : Nat.Prime 41913188839 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,353,617,10691]},
    .lucas {root := 2, primeFactors := [2,5,1069]},
    .lucas {root := 6, primeFactors := [2,3,89]}])

private lemma pr17p41917621729 : Nat.Prime 41917621729 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,3,29,15056617]},
    .lucas {root := 10, primeFactors := [2,3,131,4789]},
    .lucas {root := 2, primeFactors := [2,3,7,19]}])

private lemma pr17p41923945849 : Nat.Prime 41923945849 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,2741,637297]},
    .lucas {root := 2, primeFactors := [2,5,137]},
    .lucas {root := 7, primeFactors := [2,3,11,17,71]}])

private lemma pr17p41945446139 : Nat.Prime 41945446139 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,20972723069]},
    .lucas {root := 2, primeFactors := [2,11,53,8993449]},
    .lucas {root := 7, primeFactors := [2,3,124909]},
    .lucas {root := 18, primeFactors := [2,3,7,1487]},
    .lucas {root := 5, primeFactors := [2,743]}])

private lemma pr17p48886757641 : Nat.Prime 48886757641 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,5,7,37,83,6317]},
    .lucas {root := 2, primeFactors := [2,1579]},
    .lucas {root := 3, primeFactors := [2,3,263]}])

private lemma pr17p48891190531 : Nat.Prime 48891190531 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,7,13,1117,16033]},
    .lucas {root := 2, primeFactors := [2,3,31]},
    .lucas {root := 5, primeFactors := [2,3,167]}])

private lemma pr17p48897514651 : Nat.Prime 48897514651 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,37,8810363]},
    .lucas {root := 2, primeFactors := [2,11,400471]},
    .lucas {root := 3, primeFactors := [2,3,5,7,1907]},
    .lucas {root := 2, primeFactors := [2,953]}])

private lemma pr17p48919014941 : Nat.Prime 48919014941 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,31,223,353819]},
    .lucas {root := 2, primeFactors := [2,19,9311]},
    .lucas {root := 7, primeFactors := [2,5,7,19]}])

private lemma pr17p55860326443 : Nat.Prime 55860326443 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,199,2447,6373]},
    .lucas {root := 5, primeFactors := [2,1223]},
    .lucas {root := 5, primeFactors := [2,13,47]},
    .lucas {root := 2, primeFactors := [2,3,59]}])

private lemma pr17p55864759333 : Nat.Prime 55864759333 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,173,2621,10267]},
    .lucas {root := 2, primeFactors := [2,5,131]},
    .lucas {root := 2, primeFactors := [2,3,29,59]}])

private lemma pr17p55871083453 : Nat.Prime 55871083453 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,421,11059201]},
    .lucas {root := 7, primeFactors := [2,3,5]}])

private lemma pr17p55892583743 : Nat.Prime 55892583743 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,2161,3433,3767]},
    .lucas {root := 23, primeFactors := [2,3,5]},
    .lucas {root := 5, primeFactors := [2,3,11,13]},
    .lucas {root := 5, primeFactors := [2,7,269]}])

lemma mem3175163493 : 3175163493 ∈ A := by
  refine prColumn 3175163493 0 62683 13457 (by decide) ?_ ?_ ?_
  · exact prZero (by decide) pr17p55892583743 pr17p27097963897
  · exact prTwo (by decide) (by decide) pr17p48919014941 pr17p62683 pr17p543553
  · exact prTwo (by decide) (by decide) pr17p41945446139 pr17p13457 pr17p3050093

lemma mem3185913638 : 3185913638 ∈ A := by
  refine prColumn 3185913638 5591 104831 0 (by decide) ?_ ?_ ?_
  · exact prTwo (by decide) (by decide) pr17p55871083453 pr17p5591 pr17p4850557
  · exact prTwo (by decide) (by decide) pr17p48897514651 pr17p104831 pr17p325219
  · exact prZero (by decide) pr17p41923945849 pr17p41066601791

lemma mem3189075698 : 3189075698 ∈ A := by
  refine prColumn 3189075698 0 5839 0 (by decide) ?_ ?_ ?_
  · exact prZero (by decide) pr17p55864759333 pr17p27125788307
  · exact prTwo (by decide) (by decide) pr17p48891190531 pr17p5839 pr17p5839931
  · exact prZero (by decide) pr17p41917621729 pr17p41072925911

lemma mem3191292143 : 3191292143 ∈ A := by
  refine prColumn 3191292143 0 0 4397 (by decide) ?_ ?_ ?_
  · exact prZero (by decide) pr17p55860326443 pr17p27130221197
  · exact prZero (by decide) pr17p48886757641 pr17p34103789999
  · exact prTwo (by decide) (by decide) pr17p41913188839 pr17p4397 pr17p9342133

end JDN
end
