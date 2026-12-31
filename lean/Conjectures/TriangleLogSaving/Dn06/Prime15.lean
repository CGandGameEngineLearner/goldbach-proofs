import Conjectures.TriangleLogSaving.Dn06.ColumnSpec

open Finset DN03
open scoped Classical
noncomputable section
namespace JDN


private lemma pr15p4373 : Nat.Prime 4373 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,1093]},
    .lucas {root := 5, primeFactors := [2,3,7,13]}])

private lemma pr15p4397 : Nat.Prime 4397 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,157]}])

private lemma pr15p4423 : Nat.Prime 4423 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,11,67]}])

private lemma pr15p9587 : Nat.Prime 9587 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,4793]},
    .lucas {root := 3, primeFactors := [2,599]}])

private lemma pr15p147341 : Nat.Prime 147341 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,53,139]}])

private lemma pr15p182957 : Nat.Prime 182957 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,53,863]}])

private lemma pr15p4264063 : Nat.Prime 4264063 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,11,23,53]}])

private lemma pr15p6168023 : Nat.Prime 6168023 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,7,62939]},
    .lucas {root := 2, primeFactors := [2,31469]},
    .lucas {root := 2, primeFactors := [2,7867]},
    .lucas {root := 3, primeFactors := [2,3,19,23]}])

private lemma pr15p9257491 : Nat.Prime 9257491 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,11,1039]},
    .lucas {root := 3, primeFactors := [2,3,173]}])

private lemma pr15p9302753 : Nat.Prime 9302753 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,290711]},
    .lucas {root := 7, primeFactors := [2,5,7,4153]},
    .lucas {root := 5, primeFactors := [2,3,173]}])

private lemma pr15p26932434377 : Nat.Prime 26932434377 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,157,383,55987]},
    .lucas {root := 2, primeFactors := [2,3,7,31,43]}])

private lemma pr15p26998745089 : Nat.Prime 26998745089 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,7,127,4943]},
    .lucas {root := 7, primeFactors := [2,7,353]}])

private lemma pr15p33906003179 : Nat.Prime 33906003179 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,31,251,1307,1667]},
    .lucas {root := 2, primeFactors := [2,653]},
    .lucas {root := 2, primeFactors := [2,7,17]}])

private lemma pr15p33930636139 : Nat.Prime 33930636139 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,1429,26921]},
    .lucas {root := 6, primeFactors := [2,3,7,17]},
    .lucas {root := 13, primeFactors := [2,5,673]}])

private lemma pr15p33946333381 : Nat.Prime 33946333381 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,17,29,277,1381]},
    .lucas {root := 2, primeFactors := [2,3,5,23]}])

private lemma pr15p33972313891 : Nat.Prime 33972313891 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,587,1929149]},
    .lucas {root := 2, primeFactors := [2,13,23,1613]},
    .lucas {root := 3, primeFactors := [2,13,31]}])

private lemma pr15p40919902183 : Nat.Prime 40919902183 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,2273327899]},
    .lucas {root := 2, primeFactors := [2,3,31,113,108161]},
    .lucas {root := 3, primeFactors := [2,5,13]}])

private lemma pr15p42044664947 : Nat.Prime 42044664947 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,4993,4210361]},
    .lucas {root := 5, primeFactors := [2,3,13]},
    .lucas {root := 6, primeFactors := [2,5,7,11,1367]},
    .lucas {root := 5, primeFactors := [2,683]}])

private lemma pr15p42070645457 : Nat.Prime 42070645457 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,7,375630763]},
    .lucas {root := 2, primeFactors := [2,3,13,167,28837]},
    .lucas {root := 2, primeFactors := [2,3,89]}])

private lemma pr15p42086342699 : Nat.Prime 42086342699 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,31,678811979]},
    .lucas {root := 2, primeFactors := [2,13,26108153]},
    .lucas {root := 3, primeFactors := [2,7,127,3671]},
    .lucas {root := 13, primeFactors := [2,5,367]}])

private lemma pr15p42110975659 : Nat.Prime 42110975659 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,1699,4130957]},
    .lucas {root := 3, primeFactors := [2,3,283]},
    .lucas {root := 2, primeFactors := [2,1032739]},
    .lucas {root := 2, primeFactors := [2,3,7,67,367]}])

private lemma pr15p49018233749 : Nat.Prime 49018233749 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,1114050767]},
    .lucas {root := 7, primeFactors := [2,17,32766199]},
    .lucas {root := 3, primeFactors := [2,3,79,69127]},
    .lucas {root := 5, primeFactors := [2,3,41,281]}])

private lemma pr15p49044214259 : Nat.Prime 49044214259 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13,29,65045377]},
    .lucas {root := 7, primeFactors := [2,3,11,29,59]}])

private lemma pr15p49059911501 : Nat.Prime 49059911501 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,4733,20731]},
    .lucas {root := 5, primeFactors := [2,7,13]},
    .lucas {root := 2, primeFactors := [2,3,5,691]}])

private lemma pr15p49084544461 : Nat.Prime 49084544461 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,7,73,283,5657]},
    .lucas {root := 3, primeFactors := [2,7,101]}])

private lemma pr15p55991802551 : Nat.Prime 55991802551 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,5,1119836051]},
    .lucas {root := 6, primeFactors := [2,5,4241,5281]},
    .lucas {root := 3, primeFactors := [2,5,53]},
    .lucas {root := 7, primeFactors := [2,3,5,11]}])

private lemma pr15p56017783061 : Nat.Prime 56017783061 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,31,71,229,5557]},
    .lucas {root := 2, primeFactors := [2,3,463]}])

private lemma pr15p56033480303 : Nat.Prime 56033480303 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,23,107,11384291]},
    .lucas {root := 2, primeFactors := [2,5,1138429]},
    .lucas {root := 2, primeFactors := [2,3,83,127]}])

private lemma pr15p56058113263 : Nat.Prime 56058113263 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,9343018877]},
    .lucas {root := 2, primeFactors := [2,23,3767,26959]},
    .lucas {root := 5, primeFactors := [2,7,269]},
    .lucas {root := 6, primeFactors := [2,3,4493]},
    .lucas {root := 2, primeFactors := [2,1123]},
    .lucas {root := 2, primeFactors := [2,3,11,17]}])

lemma mem3092398733 : 3092398733 ∈ A := by
  refine prColumn 3092398733 0 0 9587 (by decide) ?_ ?_ ?_
  · exact prZero (by decide) pr15p56058113263 pr15p26932434377
  · exact prZero (by decide) pr15p49084544461 pr15p33906003179
  · exact prTwo (by decide) (by decide) pr15p42110975659 pr15p9587 pr15p4264063

lemma mem3104715213 : 3104715213 ∈ A := by
  refine prColumn 3104715213 147341 0 4397 (by decide) ?_ ?_ ?_
  · exact prTwo (by decide) (by decide) pr15p56033480303 pr15p147341 pr15p182957
  · exact prZero (by decide) pr15p49059911501 pr15p33930636139
  · exact prTwo (by decide) (by decide) pr15p42086342699 pr15p4397 pr15p9302753

lemma mem3112563834 : 3112563834 ∈ A := by
  refine prColumn 3112563834 4373 0 0 (by decide) ?_ ?_ ?_
  · exact prTwo (by decide) (by decide) pr15p56017783061 pr15p4373 pr15p6168023
  · exact prZero (by decide) pr15p49044214259 pr15p33946333381
  · exact prZero (by decide) pr15p42070645457 pr15p40919902183

lemma mem3125554089 : 3125554089 ∈ A := by
  refine prColumn 3125554089 0 0 4423 (by decide) ?_ ?_ ?_
  · exact prZero (by decide) pr15p55991802551 pr15p26998745089
  · exact prZero (by decide) pr15p49018233749 pr15p33972313891
  · exact prTwo (by decide) (by decide) pr15p42044664947 pr15p4423 pr15p9257491

end JDN
end
