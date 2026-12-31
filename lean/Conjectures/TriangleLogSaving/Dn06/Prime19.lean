import Conjectures.TriangleLogSaving.Dn06.ColumnSpec

open Finset DN03
open scoped Classical
noncomputable section
namespace JDN


private lemma pr19p4463 : Nat.Prime 4463 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,23,97]}])

private lemma pr19p6421 : Nat.Prime 6421 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,107]}])

private lemma pr19p11113 : Nat.Prime 11113 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,463]}])

private lemma pr19p14107 : Nat.Prime 14107 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,2351]},
    .lucas {root := 13, primeFactors := [2,5,47]}])

private lemma pr19p57221 : Nat.Prime 57221 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,2861]},
    .lucas {root := 2, primeFactors := [2,5,11,13]}])

private lemma pr19p98563 : Nat.Prime 98563 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,16427]},
    .lucas {root := 2, primeFactors := [2,43,191]}])

private lemma pr19p347233 : Nat.Prime 347233 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,3617]},
    .lucas {root := 3, primeFactors := [2,113]}])

private lemma pr19p476237 : Nat.Prime 476237 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,67,1777]},
    .lucas {root := 5, primeFactors := [2,3,37]}])

private lemma pr19p2425567 : Nat.Prime 2425567 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,11,13,257]}])

private lemma pr19p3708967 : Nat.Prime 3708967 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,618161]},
    .lucas {root := 3, primeFactors := [2,5,7727]},
    .lucas {root := 5, primeFactors := [2,3863]},
    .lucas {root := 5, primeFactors := [2,1931]},
    .lucas {root := 2, primeFactors := [2,5,193]}])

private lemma pr19p6415051 : Nat.Prime 6415051 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,42767]},
    .lucas {root := 5, primeFactors := [2,21383]},
    .lucas {root := 5, primeFactors := [2,10691]},
    .lucas {root := 2, primeFactors := [2,5,1069]},
    .lucas {root := 6, primeFactors := [2,3,89]}])

private lemma pr19p9230987 : Nat.Prime 9230987 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,41,112573]},
    .lucas {root := 2, primeFactors := [2,3,53,59]}])

private lemma pr19p9234971 : Nat.Prime 9234971 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,71,13007]},
    .lucas {root := 5, primeFactors := [2,7,929]}])

private lemma pr19p27243904867 : Nat.Prime 27243904867 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,379,11980609]},
    .lucas {root := 17, primeFactors := [2,3,23,2713]},
    .lucas {root := 5, primeFactors := [2,3,113]}])

private lemma pr19p27268537969 : Nat.Prime 27268537969 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,7,67,73,5531]},
    .lucas {root := 10, primeFactors := [2,5,7,79]}])

private lemma pr19p27270612667 : Nat.Prime 27270612667 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,11,29,59,101,797]}])

private lemma pr19p34242106771 : Nat.Prime 34242106771 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,5,97,3922349]},
    .lucas {root := 2, primeFactors := [2,980587]},
    .lucas {root := 2, primeFactors := [2,3,6053]},
    .lucas {root := 2, primeFactors := [2,17,89]}])

private lemma pr19p34244181469 : Nat.Prime 34244181469 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,7,967,140527]},
    .lucas {root := 5, primeFactors := [2,3,37,211]}])

private lemma pr19p41772797369 : Nat.Prime 41772797369 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5221599671]},
    .lucas {root := 7, primeFactors := [2,5,7,1013,73637]},
    .lucas {root := 2, primeFactors := [2,41,449]}])

private lemma pr19p41774872067 : Nat.Prime 41774872067 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,397,52613189]},
    .lucas {root := 2, primeFactors := [2,97,135601]},
    .lucas {root := 13, primeFactors := [2,3,5,113]}])

private lemma pr19p41792652659 : Nat.Prime 41792652659 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,41149,507821]},
    .lucas {root := 2, primeFactors := [2,3,127]},
    .lucas {root := 2, primeFactors := [2,5,25391]},
    .lucas {root := 7, primeFactors := [2,5,2539]},
    .lucas {root := 2, primeFactors := [2,3,47]}])

private lemma pr19p41799505169 : Nat.Prime 41799505169 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,83,619,50849]},
    .lucas {root := 3, primeFactors := [2,7,227]}])

private lemma pr19p48746366171 : Nat.Prime 48746366171 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,1669,2920693]},
    .lucas {root := 2, primeFactors := [2,3,139]},
    .lucas {root := 2, primeFactors := [2,3,243391]},
    .lucas {root := 3, primeFactors := [2,3,5,7,19,61]}])

private lemma pr19p48748440869 : Nat.Prime 48748440869 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,12187110217]},
    .lucas {root := 5, primeFactors := [2,3,507796259]},
    .lucas {root := 2, primeFactors := [2,253898129]},
    .lucas {root := 3, primeFactors := [2,11,17,84859]},
    .lucas {root := 2, primeFactors := [2,3,14143]},
    .lucas {root := 3, primeFactors := [2,3,2357]},
    .lucas {root := 2, primeFactors := [2,19,31]}])

private lemma pr19p48766221461 : Nat.Prime 48766221461 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,11,47,4716269]},
    .lucas {root := 2, primeFactors := [2,709,1663]},
    .lucas {root := 3, primeFactors := [2,3,277]}])

private lemma pr19p48773073971 : Nat.Prime 48773073971 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,41,103,11213]},
    .lucas {root := 2, primeFactors := [2,2803]},
    .lucas {root := 2, primeFactors := [2,3,467]}])

private lemma pr19p55719934973 : Nat.Prime 55719934973 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,13,29,36949559]},
    .lucas {root := 11, primeFactors := [2,18474779]},
    .lucas {root := 2, primeFactors := [2,7,43,30689]},
    .lucas {root := 3, primeFactors := [2,7,137]}])

private lemma pr19p55722009671 : Nat.Prime 55722009671 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,5,43,313,414013]},
    .lucas {root := 2, primeFactors := [2,3,34501]},
    .lucas {root := 7, primeFactors := [2,3,5,23]}])

private lemma pr19p55739790263 : Nat.Prime 55739790263 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,13,33377,64231]},
    .lucas {root := 5, primeFactors := [2,7,149]},
    .lucas {root := 12, primeFactors := [2,3,5,2141]},
    .lucas {root := 2, primeFactors := [2,5,107]}])

private lemma pr19p55746642773 : Nat.Prime 55746642773 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13936660693]},
    .lucas {root := 2, primeFactors := [2,3,59,2161,9109]},
    .lucas {root := 23, primeFactors := [2,3,5]},
    .lucas {root := 10, primeFactors := [2,3,11,23]}])

lemma mem3248133978 : 3248133978 ∈ A := by
  refine prColumn 3248133978 0 14107 6421 (by decide) ?_ ?_ ?_
  · exact prZero (by decide) pr19p55746642773 pr19p27243904867
  · exact prTwo (by decide) (by decide) pr19p48773073971 pr19p14107 pr19p2425567
  · exact prTwo (by decide) (by decide) pr19p41799505169 pr19p6421 pr19p6415051

lemma mem3251560233 : 3251560233 ∈ A := by
  refine prColumn 3251560233 57221 98563 4463 (by decide) ?_ ?_ ?_
  · exact prTwo (by decide) (by decide) pr19p55739790263 pr19p57221 pr19p476237
  · exact prTwo (by decide) (by decide) pr19p48766221461 pr19p98563 pr19p347233
  · exact prTwo (by decide) (by decide) pr19p41792652659 pr19p4463 pr19p9230987

lemma mem3260450529 : 3260450529 ∈ A := by
  refine prColumn 3260450529 0 0 4463 (by decide) ?_ ?_ ?_
  · exact prZero (by decide) pr19p55722009671 pr19p27268537969
  · exact prZero (by decide) pr19p48748440869 pr19p34242106771
  · exact prTwo (by decide) (by decide) pr19p41774872067 pr19p4463 pr19p9234971

lemma mem3261487878 : 3261487878 ∈ A := by
  refine prColumn 3261487878 0 0 11113 (by decide) ?_ ?_ ?_
  · exact prZero (by decide) pr19p55719934973 pr19p27270612667
  · exact prZero (by decide) pr19p48746366171 pr19p34244181469
  · exact prTwo (by decide) (by decide) pr19p41772797369 pr19p11113 pr19p3708967

end JDN
end
