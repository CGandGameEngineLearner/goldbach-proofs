import Conjectures.TriangleLogSaving.Dn06.ColumnSpec

open Finset DN03
open scoped Classical
noncomputable section
namespace JDN


private lemma pr14p4421 : Nat.Prime 4421 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,13,17]}])

private lemma pr14p4507 : Nat.Prime 4507 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,751]}])

private lemma pr14p5333 : Nat.Prime 5333 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,31,43]}])

private lemma pr14p6173 : Nat.Prime 6173 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,1543]},
    .lucas {root := 5, primeFactors := [2,3,257]}])

private lemma pr14p11093 : Nat.Prime 11093 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,47,59]}])

private lemma pr14p12941 : Nat.Prime 12941 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,647]}])

private lemma pr14p21517 : Nat.Prime 21517 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,11,163]}])

private lemma pr14p48449 : Nat.Prime 48449 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,757]}])

private lemma pr14p698849 : Nat.Prime 698849 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,21839]},
    .lucas {root := 11, primeFactors := [2,61,179]}])

private lemma pr14p1249111 : Nat.Prime 1249111 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,13879]},
    .lucas {root := 6, primeFactors := [2,3,257]}])

private lemma pr14p2077297 : Nat.Prime 2077297 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,13,3329]},
    .lucas {root := 3, primeFactors := [2,13]}])

private lemma pr14p3052003 : Nat.Prime 3052003 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,271,1877]},
    .lucas {root := 2, primeFactors := [2,7,67]}])

private lemma pr14p6614197 : Nat.Prime 6614197 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,79,6977]},
    .lucas {root := 3, primeFactors := [2,109]}])

private lemma pr14p7655027 : Nat.Prime 7655027 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,197,19429]},
    .lucas {root := 6, primeFactors := [2,3,1619]},
    .lucas {root := 2, primeFactors := [2,809]}])

private lemma pr14p9066803 : Nat.Prime 9066803 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,587,7723]},
    .lucas {root := 3, primeFactors := [2,3,11,13]}])

private lemma pr14p9235943 : Nat.Prime 9235943 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,113,40867]},
    .lucas {root := 2, primeFactors := [2,3,7,139]}])

private lemma pr14p26884966399 : Nat.Prime 26884966399 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,4480827733]},
    .lucas {root := 2, primeFactors := [2,3,193,644909]},
    .lucas {root := 2, primeFactors := [2,11,14657]},
    .lucas {root := 3, primeFactors := [2,229]}])

private lemma pr14p26916943517 : Nat.Prime 26916943517 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,23,79,3703487]},
    .lucas {root := 5, primeFactors := [2,271,6833]},
    .lucas {root := 3, primeFactors := [2,7,61]}])

private lemma pr14p33850690189 : Nat.Prime 33850690189 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,31,929,1999]},
    .lucas {root := 3, primeFactors := [2,3,37]}])

private lemma pr14p33890512319 : Nat.Prime 33890512319 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,13,199,6550157]},
    .lucas {root := 2, primeFactors := [2,1637539]},
    .lucas {root := 2, primeFactors := [2,3,7,127,307]}])

private lemma pr14p42126466519 : Nat.Prime 42126466519 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,3559,657589]},
    .lucas {root := 3, primeFactors := [2,3,593]},
    .lucas {root := 10, primeFactors := [2,3,54799]},
    .lucas {root := 3, primeFactors := [2,3,9133]},
    .lucas {root := 6, primeFactors := [2,3,761]}])

private lemma pr14p42158443637 : Nat.Prime 42158443637 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,113,93270893]},
    .lucas {root := 2, primeFactors := [2,11,13,163061]},
    .lucas {root := 3, primeFactors := [2,5,31,263]}])

private lemma pr14p42161109559 : Nat.Prime 42161109559 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,73,97,383,2591]},
    .lucas {root := 7, primeFactors := [2,5,7,37]}])

private lemma pr14p42166288649 : Nat.Prime 42166288649 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,11,107,4478153]},
    .lucas {root := 3, primeFactors := [2,7,79967]},
    .lucas {root := 5, primeFactors := [2,39983]},
    .lucas {root := 5, primeFactors := [2,19991]},
    .lucas {root := 11, primeFactors := [2,5,1999]},
    .lucas {root := 3, primeFactors := [2,3,37]}])

private lemma pr14p49100035321 : Nat.Prime 49100035321 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,5,7,19484141]},
    .lucas {root := 10, primeFactors := [2,5,13,137,547]}])

private lemma pr14p49132012439 : Nat.Prime 49132012439 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,24566006219]},
    .lucas {root := 6, primeFactors := [2,13,37,137,186397]},
    .lucas {root := 2, primeFactors := [2,3,7,317]}])

private lemma pr14p49134678361 : Nat.Prime 49134678361 := by
  primality (cert := .witnesses [.lucas {root := 21, primeFactors := [2,3,5,37,1307,8467]},
    .lucas {root := 2, primeFactors := [2,653]},
    .lucas {root := 2, primeFactors := [2,3,17,83]}])

private lemma pr14p49139857451 : Nat.Prime 49139857451 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,17,269,214913]},
    .lucas {root := 6, primeFactors := [2,23,73]}])

private lemma pr14p56073604123 : Nat.Prime 56073604123 := by
  primality (cert := .witnesses [.lucas {root := 14, primeFactors := [2,3,3115200229]},
    .lucas {root := 2, primeFactors := [2,3,7,367,101051]},
    .lucas {root := 2, primeFactors := [2,5,43,47]}])

private lemma pr14p56105581241 : Nat.Prime 56105581241 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,1787,784913]},
    .lucas {root := 2, primeFactors := [2,19,47]},
    .lucas {root := 3, primeFactors := [2,49057]},
    .lucas {root := 5, primeFactors := [2,3,7,73]}])

private lemma pr14p56108247163 : Nat.Prime 56108247163 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,11,77284087]},
    .lucas {root := 3, primeFactors := [2,3,11,1170971]},
    .lucas {root := 2, primeFactors := [2,5,19,6163]},
    .lucas {root := 3, primeFactors := [2,3,13,79]}])

private lemma pr14p56113426253 : Nat.Prime 56113426253 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13,191,434597]},
    .lucas {root := 2, primeFactors := [2,108649]},
    .lucas {root := 11, primeFactors := [2,3,503]}])

lemma mem3064742238 : 3064742238 ∈ A := by
  refine prColumn 3064742238 21517 0 5333 (by decide) ?_ ?_ ?_
  · exact prTwo (by decide) (by decide) pr14p56113426253 pr14p21517 pr14p1249111
  · exact prZero (by decide) pr14p49139857451 pr14p33850690189
  · exact prTwo (by decide) (by decide) pr14p42166288649 pr14p5333 pr14p7655027

lemma mem3067331783 : 3067331783 ∈ A := by
  refine prColumn 3067331783 12941 11093 6173 (by decide) ?_ ?_ ?_
  · exact prTwo (by decide) (by decide) pr14p56108247163 pr14p12941 pr14p2077297
  · exact prTwo (by decide) (by decide) pr14p49134678361 pr14p11093 pr14p3052003
  · exact prTwo (by decide) (by decide) pr14p42161109559 pr14p6173 pr14p6614197

lemma mem3068664744 : 3068664744 ∈ A := by
  refine prColumn 3068664744 0 48449 4421 (by decide) ?_ ?_ ?_
  · exact prZero (by decide) pr14p56105581241 pr14p26884966399
  · exact prTwo (by decide) (by decide) pr14p49132012439 pr14p48449 pr14p698849
  · exact prTwo (by decide) (by decide) pr14p42158443637 pr14p4421 pr14p9235943

lemma mem3084653303 : 3084653303 ∈ A := by
  refine prColumn 3084653303 0 0 4507 (by decide) ?_ ?_ ?_
  · exact prZero (by decide) pr14p56073604123 pr14p26916943517
  · exact prZero (by decide) pr14p49100035321 pr14p33890512319
  · exact prTwo (by decide) (by decide) pr14p42126466519 pr14p4507 pr14p9066803

end JDN
end
