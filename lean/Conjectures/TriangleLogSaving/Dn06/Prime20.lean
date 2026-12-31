import Conjectures.TriangleLogSaving.Dn06.ColumnSpec

open Finset DN03
open scoped Classical
noncomputable section
namespace JDN


private lemma pr20p4943 : Nat.Prime 4943 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,7,353]}])

private lemma pr20p6661 : Nat.Prime 6661 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,37]}])

private lemma pr20p10613 : Nat.Prime 10613 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,379]}])

private lemma pr20p39839 : Nat.Prime 39839 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,19919]},
    .lucas {root := 7, primeFactors := [2,23,433]}])

private lemma pr20p67741 : Nat.Prime 67741 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,1129]},
    .lucas {root := 11, primeFactors := [2,3,47]}])

private lemma pr20p93281 : Nat.Prime 93281 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,11,53]}])

private lemma pr20p293177 : Nat.Prime 293177 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,13,2819]},
    .lucas {root := 2, primeFactors := [2,1409]},
    .lucas {root := 3, primeFactors := [2,11]}])

private lemma pr20p609601 : Nat.Prime 609601 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,5,127]}])

private lemma pr20p860381 : Nat.Prime 860381 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,43019]},
    .lucas {root := 2, primeFactors := [2,137,157]}])

private lemma pr20p3233903 : Nat.Prime 3233903 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,7,32999]},
    .lucas {root := 7, primeFactors := [2,7,2357]},
    .lucas {root := 2, primeFactors := [2,19,31]}])

private lemma pr20p5523599 : Nat.Prime 5523599 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,449,6151]},
    .lucas {root := 3, primeFactors := [2,3,5,41]}])

private lemma pr20p6198601 : Nat.Prime 6198601 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,10331]},
    .lucas {root := 2, primeFactors := [2,5,1033]},
    .lucas {root := 5, primeFactors := [2,3,43]}])

private lemma pr20p27341743657 : Nat.Prime 27341743657 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,59,2287,8443]},
    .lucas {root := 19, primeFactors := [2,3,127]},
    .lucas {root := 2, primeFactors := [2,3,7,67]}])

private lemma pr20p34315312459 : Nat.Prime 34315312459 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,593,1377793]},
    .lucas {root := 5, primeFactors := [2,3,13,23]}])

private lemma pr20p41250287461 : Nat.Prime 41250287461 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,467,1472173]},
    .lucas {root := 2, primeFactors := [2,3,13,9437]},
    .lucas {root := 2, primeFactors := [2,7,337]}])

private lemma pr20p41695566299 : Nat.Prime 41695566299 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,20847783149]},
    .lucas {root := 2, primeFactors := [2,5211945787]},
    .lucas {root := 2, primeFactors := [2,3,911,953521]},
    .lucas {root := 22, primeFactors := [2,3,5,29,137]}])

private lemma pr20p41701666379 : Nat.Prime 41701666379 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,379,55015391]},
    .lucas {root := 7, primeFactors := [2,5,31,103,1723]},
    .lucas {root := 3, primeFactors := [2,3,7,41]}])

private lemma pr20p41740260179 : Nat.Prime 41740260179 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,73,2423,117991]},
    .lucas {root := 5, primeFactors := [2,7,173]},
    .lucas {root := 3, primeFactors := [2,3,5,19,23]}])

private lemma pr20p48669135101 : Nat.Prime 48669135101 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,17,31,923513]},
    .lucas {root := 3, primeFactors := [2,241,479]}])

private lemma pr20p48675235181 : Nat.Prime 48675235181 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,11,13,107,159059]},
    .lucas {root := 2, primeFactors := [2,67,1187]},
    .lucas {root := 2, primeFactors := [2,593]}])

private lemma pr20p48713828981 : Nat.Prime 48713828981 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,1051,2317499]},
    .lucas {root := 7, primeFactors := [2,3,5,7]},
    .lucas {root := 2, primeFactors := [2,31,37379]},
    .lucas {root := 2, primeFactors := [2,11,1699]},
    .lucas {root := 3, primeFactors := [2,3,283]}])

private lemma pr20p55642703903 : Nat.Prime 55642703903 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,887,31365673]},
    .lucas {root := 7, primeFactors := [2,3,13,229,439]}])

private lemma pr20p55648803983 : Nat.Prime 55648803983 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,41,47,14439233]},
    .lucas {root := 3, primeFactors := [2,225613]},
    .lucas {root := 5, primeFactors := [2,3,2089]},
    .lucas {root := 7, primeFactors := [2,3,29]}])

private lemma pr20p55687397783 : Nat.Prime 55687397783 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,27843698891]},
    .lucas {root := 2, primeFactors := [2,5,7,523,760549]},
    .lucas {root := 2, primeFactors := [2,3,61,1039]},
    .lucas {root := 3, primeFactors := [2,3,173]}])

lemma mem3277756473 : 3277756473 ∈ A := by
  refine prColumn 3277756473 4943 39839 0 (by decide) ?_ ?_ ?_
  · exact prTwo (by decide) (by decide) pr20p55687397783 pr20p4943 pr20p5523599
  · exact prTwo (by decide) (by decide) pr20p48713828981 pr20p39839 pr20p860381
  · exact prZero (by decide) pr20p41740260179 pr20p41250287461

lemma mem3297053373 : 3297053373 ∈ A := by
  refine prColumn 3297053373 0 0 6661 (by decide) ?_ ?_ ?_
  · exact prZero (by decide) pr20p55648803983 pr20p27341743657
  · exact prZero (by decide) pr20p48675235181 pr20p34315312459
  · exact prTwo (by decide) (by decide) pr20p41701666379 pr20p6661 pr20p6198601

lemma mem3300103413 : 3300103413 ∈ A := by
  refine prColumn 3300103413 93281 10613 67741 (by decide) ?_ ?_ ?_
  · exact prTwo (by decide) (by decide) pr20p55642703903 pr20p93281 pr20p293177
  · exact prTwo (by decide) (by decide) pr20p48669135101 pr20p10613 pr20p3233903
  · exact prTwo (by decide) (by decide) pr20p41695566299 pr20p67741 pr20p609601

end JDN
end
