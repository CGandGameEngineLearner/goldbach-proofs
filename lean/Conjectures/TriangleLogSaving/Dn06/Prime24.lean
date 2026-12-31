import Conjectures.TriangleLogSaving.Dn06.ColumnSpec

open Finset DN03
open scoped Classical
noncomputable section
namespace JDN


private lemma pr24p4519 : Nat.Prime 4519 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,251]}])

private lemma pr24p4733 : Nat.Prime 4733 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,7,13]}])

private lemma pr24p5297 : Nat.Prime 5297 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,331]}])

private lemma pr24p6709 : Nat.Prime 6709 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,13,43]}])

private lemma pr24p20789 : Nat.Prime 20789 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5197]},
    .lucas {root := 7, primeFactors := [2,3,433]}])

private lemma pr24p1658411 : Nat.Prime 1658411 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,13,12757]},
    .lucas {root := 2, primeFactors := [2,3,1063]},
    .lucas {root := 3, primeFactors := [2,3,59]}])

private lemma pr24p5812559 : Nat.Prime 5812559 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,2906279]},
    .lucas {root := 17, primeFactors := [2,19,76481]},
    .lucas {root := 3, primeFactors := [2,5,239]}])

private lemma pr24p6178309 : Nat.Prime 6178309 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,514859]},
    .lucas {root := 2, primeFactors := [2,127,2027]},
    .lucas {root := 2, primeFactors := [2,1013]}])

private lemma pr24p6512747 : Nat.Prime 6512747 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,53,61441]},
    .lucas {root := 17, primeFactors := [2,3,5]}])

private lemma pr24p9173209 : Nat.Prime 9173209 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,11,34747]},
    .lucas {root := 2, primeFactors := [2,3,5791]},
    .lucas {root := 6, primeFactors := [2,3,5,193]}])

private lemma pr24p27503137477 : Nat.Prime 27503137477 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,107,467,15289]},
    .lucas {root := 11, primeFactors := [2,3,7,13]}])

private lemma pr24p27506593867 : Nat.Prime 27506593867 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,47,1933,50461]},
    .lucas {root := 5, primeFactors := [2,3,7,23]},
    .lucas {root := 7, primeFactors := [2,3,5,29]}])

private lemma pr24p27524452057 : Nat.Prime 27524452057 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,353,1759,1847]},
    .lucas {root := 6, primeFactors := [2,3,293]},
    .lucas {root := 5, primeFactors := [2,13,71]}])

private lemma pr24p34480162669 : Nat.Prime 34480162669 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,2339,175493]},
    .lucas {root := 2, primeFactors := [2,7,167]},
    .lucas {root := 2, primeFactors := [2,73,601]}])

private lemma pr24p34484410549 : Nat.Prime 34484410549 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,7,43,3182393]},
    .lucas {root := 3, primeFactors := [2,397799]},
    .lucas {root := 31, primeFactors := [2,198899]},
    .lucas {root := 6, primeFactors := [2,7,14207]},
    .lucas {root := 5, primeFactors := [2,7103]},
    .lucas {root := 5, primeFactors := [2,53,67]}])

private lemma pr24p41457979351 : Nat.Prime 41457979351 := by
  primality (cert := .witnesses [.lucas {root := 21, primeFactors := [2,3,5,5563,16561]},
    .lucas {root := 2, primeFactors := [2,3,103]},
    .lucas {root := 7, primeFactors := [2,3,5,23]}])

private lemma pr24p41471589661 : Nat.Prime 41471589661 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,691193161]},
    .lucas {root := 11, primeFactors := [2,3,5,7,274283]},
    .lucas {root := 2, primeFactors := [2,29,4729]},
    .lucas {root := 17, primeFactors := [2,3,197]}])

private lemma pr24p41518957979 : Nat.Prime 41518957979 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,23,902586043]},
    .lucas {root := 3, primeFactors := [2,3,50143669]},
    .lucas {root := 2, primeFactors := [2,3,29,89,1619]},
    .lucas {root := 2, primeFactors := [2,809]}])

private lemma pr24p41532568289 : Nat.Prime 41532568289 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,1297892759]},
    .lucas {root := 7, primeFactors := [2,1907,340297]},
    .lucas {root := 2, primeFactors := [2,953]},
    .lucas {root := 5, primeFactors := [2,3,11,1289]},
    .lucas {root := 6, primeFactors := [2,7,23]}])

private lemma pr24p41536816169 : Nat.Prime 41536816169 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5192102021]},
    .lucas {root := 10, primeFactors := [2,5,7,67,553529]},
    .lucas {root := 3, primeFactors := [2,69191]},
    .lucas {root := 11, primeFactors := [2,5,11,17,37]}])

private lemma pr24p41540272559 : Nat.Prime 41540272559 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,191,108744169]},
    .lucas {root := 11, primeFactors := [2,3,13,71,4909]},
    .lucas {root := 6, primeFactors := [2,3,409]}])

private lemma pr24p48492526781 : Nat.Prime 48492526781 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,48857,49627]},
    .lucas {root := 3, primeFactors := [2,31,197]},
    .lucas {root := 3, primeFactors := [2,3,919]}])

private lemma pr24p48506137091 : Nat.Prime 48506137091 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,47,6709,15383]},
    .lucas {root := 2, primeFactors := [2,3,13,43]},
    .lucas {root := 5, primeFactors := [2,7691]},
    .lucas {root := 2, primeFactors := [2,5,769]}])

private lemma pr24p48510384971 : Nat.Prime 48510384971 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,25373,191189]},
    .lucas {root := 2, primeFactors := [2,6343]},
    .lucas {root := 3, primeFactors := [2,3,7,151]},
    .lucas {root := 2, primeFactors := [2,47797]},
    .lucas {root := 5, primeFactors := [2,3,7,569]}])

private lemma pr24p48513841361 : Nat.Prime 48513841361 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,5,3083,196699]},
    .lucas {root := 2, primeFactors := [2,23,67]},
    .lucas {root := 2, primeFactors := [2,3,32783]},
    .lucas {root := 7, primeFactors := [2,37,443]}])

private lemma pr24p55466095583 : Nat.Prime 55466095583 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,68713,403607]},
    .lucas {root := 5, primeFactors := [2,3,7,409]},
    .lucas {root := 5, primeFactors := [2,7,127,227]}])

private lemma pr24p55479705893 : Nat.Prime 55479705893 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13,31,883,38977]},
    .lucas {root := 5, primeFactors := [2,3,7,29]}])

private lemma pr24p55483953773 : Nat.Prime 55483953773 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13,1066999111]},
    .lucas {root := 17, primeFactors := [2,3,5,113,449,701]}])

private lemma pr24p55487410163 : Nat.Prime 55487410163 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,23,83,491,29599]},
    .lucas {root := 13, primeFactors := [2,3,4933]},
    .lucas {root := 2, primeFactors := [2,3,137]}])

lemma mem3377750283 : 3377750283 ∈ A := by
  refine prColumn 3377750283 0 20789 6709 (by decide) ?_ ?_ ?_
  · exact prZero (by decide) pr24p55487410163 pr24p27503137477
  · exact prTwo (by decide) (by decide) pr24p48513841361 pr24p20789 pr24p1658411
  · exact prTwo (by decide) (by decide) pr24p41540272559 pr24p6709 pr24p6178309

lemma mem3379478478 : 3379478478 ∈ A := by
  refine prColumn 3379478478 0 0 4519 (by decide) ?_ ?_ ?_
  · exact prZero (by decide) pr24p55483953773 pr24p27506593867
  · exact prZero (by decide) pr24p48510384971 pr24p34480162669
  · exact prTwo (by decide) (by decide) pr24p41536816169 pr24p4519 pr24p9173209

lemma mem3381602418 : 3381602418 ∈ A := by
  refine prColumn 3381602418 4733 0 0 (by decide) ?_ ?_ ?_
  · exact prTwo (by decide) (by decide) pr24p55479705893 pr24p4733 pr24p5812559
  · exact prZero (by decide) pr24p48506137091 pr24p34484410549
  · exact prZero (by decide) pr24p41532568289 pr24p41457979351

lemma mem3388407573 : 3388407573 ∈ A := by
  refine prColumn 3388407573 0 5297 0 (by decide) ?_ ?_ ?_
  · exact prZero (by decide) pr24p55466095583 pr24p27524452057
  · exact prTwo (by decide) (by decide) pr24p48492526781 pr24p5297 pr24p6512747
  · exact prZero (by decide) pr24p41518957979 pr24p41471589661

end JDN
end
