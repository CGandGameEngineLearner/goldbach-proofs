import Conjectures.TriangleLogSaving.Dn06.ColumnSpec

open Finset DN03
open scoped Classical
noncomputable section
namespace JDN


private lemma pr22p4441 : Nat.Prime 4441 := by
  primality (cert := .witnesses [.lucas {root := 21, primeFactors := [2,3,5,37]}])

private lemma pr22p4481 : Nat.Prime 4481 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,7]}])

private lemma pr22p4799 : Nat.Prime 4799 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,2399]},
    .lucas {root := 11, primeFactors := [2,11,109]}])

private lemma pr22p5347 : Nat.Prime 5347 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,11]}])

private lemma pr22p33851 : Nat.Prime 33851 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,677]}])

private lemma pr22p45943 : Nat.Prime 45943 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,13,19,31]}])

private lemma pr22p50497 : Nat.Prime 50497 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,263]}])

private lemma pr22p597409 : Nat.Prime 597409 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,7,127]}])

private lemma pr22p819583 : Nat.Prime 819583 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,23,5939]},
    .lucas {root := 2, primeFactors := [2,2969]},
    .lucas {root := 3, primeFactors := [2,7,53]}])

private lemma pr22p1016749 : Nat.Prime 1016749 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,61,463]}])

private lemma pr22p6430927 : Nat.Prime 6430927 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,1071821]},
    .lucas {root := 2, primeFactors := [2,5,53591]},
    .lucas {root := 13, primeFactors := [2,5,23,233]}])

private lemma pr22p7170851 : Nat.Prime 7170851 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,173,829]}])

private lemma pr22p9237121 : Nat.Prime 9237121 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,17,283]}])

private lemma pr22p9320851 : Nat.Prime 9320851 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,5,7,11,269]}])

private lemma pr22p27412597867 : Nat.Prime 27412597867 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,4568766311]},
    .lucas {root := 7, primeFactors := [2,5,101,4523531]},
    .lucas {root := 6, primeFactors := [2,5,11,17,41,59]}])

private lemma pr22p27439345147 : Nat.Prime 27439345147 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,31,107,503,2741]},
    .lucas {root := 2, primeFactors := [2,5,137]}])

private lemma pr22p27444401597 : Nat.Prime 27444401597 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,23,193,1545641]},
    .lucas {root := 3, primeFactors := [2,5,17,2273]},
    .lucas {root := 3, primeFactors := [2,71]}])

private lemma pr22p34420330489 : Nat.Prime 34420330489 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,59,24308143]},
    .lucas {root := 3, primeFactors := [2,3,79,51283]},
    .lucas {root := 2, primeFactors := [2,3,7,11,37]}])

private lemma pr22p41359735471 : Nat.Prime 41359735471 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,1378657849]},
    .lucas {root := 11, primeFactors := [2,3,57444077]},
    .lucas {root := 2, primeFactors := [2,1381,10399]},
    .lucas {root := 2, primeFactors := [2,3,5,23]},
    .lucas {root := 6, primeFactors := [2,3,1733]},
    .lucas {root := 2, primeFactors := [2,433]}])

private lemma pr22p41596648349 : Nat.Prime 41596648349 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,61,170478067]},
    .lucas {root := 2, primeFactors := [2,3,11,29,89069]},
    .lucas {root := 2, primeFactors := [2,7,3181]},
    .lucas {root := 7, primeFactors := [2,3,5,53]}])

private lemma pr22p41599008439 : Nat.Prime 41599008439 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,13,31,61,139,2029]},
    .lucas {root := 2, primeFactors := [2,3,13]}])

private lemma pr22p41604064889 : Nat.Prime 41604064889 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,149,34902739]},
    .lucas {root := 3, primeFactors := [2,3,13,16573]},
    .lucas {root := 2, primeFactors := [2,3,1381]},
    .lucas {root := 2, primeFactors := [2,3,5,23]}])

private lemma pr22p41630812169 : Nat.Prime 41630812169 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,11,17,569,48907]},
    .lucas {root := 2, primeFactors := [2,3,11,13,19]}])

private lemma pr22p48570217151 : Nat.Prime 48570217151 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,5,7,13,10674773]},
    .lucas {root := 2, primeFactors := [2,2668693]},
    .lucas {root := 5, primeFactors := [2,3,13,17107]},
    .lucas {root := 3, primeFactors := [2,3,2851]},
    .lucas {root := 2, primeFactors := [2,3,5,19]}])

private lemma pr22p48572577241 : Nat.Prime 48572577241 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,5,11,107,343901]},
    .lucas {root := 2, primeFactors := [2,5,19,181]}])

private lemma pr22p48577633691 : Nat.Prime 48577633691 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,23,4919,42937]},
    .lucas {root := 13, primeFactors := [2,2459]},
    .lucas {root := 2, primeFactors := [2,1229]},
    .lucas {root := 2, primeFactors := [2,307]},
    .lucas {root := 5, primeFactors := [2,3,1789]},
    .lucas {root := 6, primeFactors := [2,3,149]}])

private lemma pr22p48604380971 : Nat.Prime 48604380971 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,47351,102647]},
    .lucas {root := 13, primeFactors := [2,5,947]},
    .lucas {root := 5, primeFactors := [2,17,3019]},
    .lucas {root := 2, primeFactors := [2,3,503]}])

private lemma pr22p55543785953 : Nat.Prime 55543785953 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,1735743311]},
    .lucas {root := 7, primeFactors := [2,5,7,83,179,1669]},
    .lucas {root := 2, primeFactors := [2,3,139]}])

private lemma pr22p55546146043 : Nat.Prime 55546146043 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,101,131,699697]},
    .lucas {root := 7, primeFactors := [2,3,43,113]}])

private lemma pr22p55551202493 : Nat.Prime 55551202493 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13887800623]},
    .lucas {root := 3, primeFactors := [2,3,53,4852481]},
    .lucas {root := 3, primeFactors := [2,5,17,223]}])

private lemma pr22p55577949773 : Nat.Prime 55577949773 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,69857,198899]},
    .lucas {root := 3, primeFactors := [2,37,59]},
    .lucas {root := 6, primeFactors := [2,7,14207]},
    .lucas {root := 5, primeFactors := [2,7103]},
    .lucas {root := 5, primeFactors := [2,53,67]}])

lemma mem3332480478 : 3332480478 ∈ A := by
  refine prColumn 3332480478 0 5347 0 (by decide) ?_ ?_ ?_
  · exact prZero (by decide) pr22p55577949773 pr22p27412597867
  · exact prTwo (by decide) (by decide) pr22p48604380971 pr22p5347 pr22p6430927
  · exact prZero (by decide) pr22p41630812169 pr22p41359735471

lemma mem3345854118 : 3345854118 ∈ A := by
  refine prColumn 3345854118 0 4799 50497 (by decide) ?_ ?_ ?_
  · exact prZero (by decide) pr22p55551202493 pr22p27439345147
  · exact prTwo (by decide) (by decide) pr22p48577633691 pr22p4799 pr22p7170851
  · exact prTwo (by decide) (by decide) pr22p41604064889 pr22p50497 pr22p819583

lemma mem3348382343 : 3348382343 ∈ A := by
  refine prColumn 3348382343 0 33851 4481 (by decide) ?_ ?_ ?_
  · exact prZero (by decide) pr22p55546146043 pr22p27444401597
  · exact prTwo (by decide) (by decide) pr22p48572577241 pr22p33851 pr22p1016749
  · exact prTwo (by decide) (by decide) pr22p41599008439 pr22p4481 pr22p9237121

lemma mem3349562388 : 3349562388 ∈ A := by
  refine prColumn 3349562388 45943 0 4441 (by decide) ?_ ?_ ?_
  · exact prTwo (by decide) (by decide) pr22p55543785953 pr22p45943 pr22p597409
  · exact prZero (by decide) pr22p48570217151 pr22p34420330489
  · exact prTwo (by decide) (by decide) pr22p41596648349 pr22p4441 pr22p9320851

end JDN
end
