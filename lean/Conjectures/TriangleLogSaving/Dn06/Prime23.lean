import Conjectures.TriangleLogSaving.Dn06.ColumnSpec

open Finset DN03
open scoped Classical
noncomputable section
namespace JDN


private lemma pr23p4447 : Nat.Prime 4447 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,13,19]}])

private lemma pr23p4517 : Nat.Prime 4517 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,1129]},
    .lucas {root := 11, primeFactors := [2,3,47]}])

private lemma pr23p6949 : Nat.Prime 6949 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,193]}])

private lemma pr23p10861 : Nat.Prime 10861 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,181]}])

private lemma pr23p3812791 : Nat.Prime 3812791 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,73,1741]},
    .lucas {root := 2, primeFactors := [2,3,5,29]}])

private lemma pr23p4958761 : Nat.Prime 4958761 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,5,31,43]}])

private lemma pr23p6078851 : Nat.Prime 6078851 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,121577]},
    .lucas {root := 5, primeFactors := [2,7,13,167]}])

private lemma pr23p9319789 : Nat.Prime 9319789 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,29,79,113]}])

private lemma pr23p27463585447 : Nat.Prime 27463585447 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,11,138704977]},
    .lucas {root := 5, primeFactors := [2,3,151,6379]},
    .lucas {root := 2, primeFactors := [2,3,1063]},
    .lucas {root := 3, primeFactors := [2,3,59]}])

private lemma pr23p27484861387 : Nat.Prime 27484861387 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,4580810231]},
    .lucas {root := 7, primeFactors := [2,5,239,431,4447]},
    .lucas {root := 3, primeFactors := [2,3,13,19]}])

private lemma pr23p27497964079 : Nat.Prime 27497964079 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,13,197,22093]},
    .lucas {root := 6, primeFactors := [2,3,7,263]}])

private lemma pr23p34431738769 : Nat.Prime 34431738769 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,7,223,51059]},
    .lucas {root := 2, primeFactors := [2,7,521]}])

private lemma pr23p34437154249 : Nat.Prime 34437154249 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,3,7,23,2970769]},
    .lucas {root := 22, primeFactors := [2,3,59,1049]},
    .lucas {root := 3, primeFactors := [2,131]}])

private lemma pr23p34471532881 : Nat.Prime 34471532881 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,5,1773227]},
    .lucas {root := 2, primeFactors := [2,7,13,9743]},
    .lucas {root := 5, primeFactors := [2,4871]},
    .lucas {root := 11, primeFactors := [2,5,487]}])

private lemma pr23p41405307571 : Nat.Prime 41405307571 := by
  primality (cert := .witnesses [.lucas {root := 12, primeFactors := [2,3,5,11,13941181]},
    .lucas {root := 2, primeFactors := [2,3,5,11,2347]},
    .lucas {root := 3, primeFactors := [2,3,17,23]}])

private lemma pr23p41431998991 : Nat.Prime 41431998991 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,53,73,491,727]}])

private lemma pr23p41545445957 : Nat.Prime 41545445957 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,31,6837631]},
    .lucas {root := 11, primeFactors := [2,3,5,113,2017]},
    .lucas {root := 5, primeFactors := [2,3,7]}])

private lemma pr23p41558548649 : Nat.Prime 41558548649 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,521,9970861]},
    .lucas {root := 2, primeFactors := [2,3,5,137,1213]},
    .lucas {root := 2, primeFactors := [2,3,101]}])

private lemma pr23p41579824589 : Nat.Prime 41579824589 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,10394956147]},
    .lucas {root := 3, primeFactors := [2,3,31,1117,50033]},
    .lucas {root := 2, primeFactors := [2,3,31]},
    .lucas {root := 5, primeFactors := [2,53,59]}])

private lemma pr23p41585240069 : Nat.Prime 41585240069 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,23,41,11024719]},
    .lucas {root := 15, primeFactors := [2,3,1837453]},
    .lucas {root := 14, primeFactors := [2,3,19,8059]},
    .lucas {root := 3, primeFactors := [2,3,17,79]}])

private lemma pr23p48519014759 : Nat.Prime 48519014759 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,13781,1760359]},
    .lucas {root := 7, primeFactors := [2,5,13,53]},
    .lucas {root := 3, primeFactors := [2,3,29,67,151]}])

private lemma pr23p48532117451 : Nat.Prime 48532117451 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,37,71,369487]},
    .lucas {root := 3, primeFactors := [2,3,13,1579]},
    .lucas {root := 3, primeFactors := [2,3,263]}])

private lemma pr23p48553393391 : Nat.Prime 48553393391 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,5,4855339339]},
    .lucas {root := 2, primeFactors := [2,3,809223223]},
    .lucas {root := 5, primeFactors := [2,3,17,293,27077]},
    .lucas {root := 2, primeFactors := [2,7,967]}])

private lemma pr23p48558808871 : Nat.Prime 48558808871 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,5,11,13,83,2861]},
    .lucas {root := 2, primeFactors := [2,5,11,13]}])

private lemma pr23p55492583561 : Nat.Prime 55492583561 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,1387314589]},
    .lucas {root := 2, primeFactors := [2,3,11,101,104059]},
    .lucas {root := 2, primeFactors := [2,3,41,47]}])

private lemma pr23p55505686253 : Nat.Prime 55505686253 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,19,730337977]},
    .lucas {root := 5, primeFactors := [2,3,10143583]},
    .lucas {root := 3, primeFactors := [2,3,1690597]},
    .lucas {root := 6, primeFactors := [2,3,151,311]}])

private lemma pr23p55526962193 : Nat.Prime 55526962193 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,13,14243,18743]},
    .lucas {root := 2, primeFactors := [2,7121]},
    .lucas {root := 3, primeFactors := [2,5,89]},
    .lucas {root := 5, primeFactors := [2,9371]},
    .lucas {root := 2, primeFactors := [2,5,937]}])

private lemma pr23p55532377673 : Nat.Prime 55532377673 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,6941547209]},
    .lucas {root := 3, primeFactors := [2,37,211,111143]},
    .lucas {root := 5, primeFactors := [2,61,911]}])

lemma mem3355266528 : 3355266528 ∈ A := by
  refine prColumn 3355266528 4517 0 0 (by decide) ?_ ?_ ?_
  · exact prTwo (by decide) (by decide) pr23p55532377673 pr23p4517 pr23p6078851
  · exact prZero (by decide) pr23p48558808871 pr23p34431738769
  · exact prZero (by decide) pr23p41585240069 pr23p41405307571

lemma mem3357974268 : 3357974268 ∈ A := by
  refine prColumn 3357974268 0 0 10861 (by decide) ?_ ?_ ?_
  · exact prZero (by decide) pr23p55526962193 pr23p27463585447
  · exact prZero (by decide) pr23p48553393391 pr23p34437154249
  · exact prTwo (by decide) (by decide) pr23p41579824589 pr23p10861 pr23p3812791

lemma mem3368612238 : 3368612238 ∈ A := by
  refine prColumn 3368612238 0 6949 0 (by decide) ?_ ?_ ?_
  · exact prZero (by decide) pr23p55505686253 pr23p27484861387
  · exact prTwo (by decide) (by decide) pr23p48532117451 pr23p6949 pr23p4958761
  · exact prZero (by decide) pr23p41558548649 pr23p41431998991

lemma mem3375163584 : 3375163584 ∈ A := by
  refine prColumn 3375163584 0 0 4447 (by decide) ?_ ?_ ?_
  · exact prZero (by decide) pr23p55492583561 pr23p27497964079
  · exact prZero (by decide) pr23p48519014759 pr23p34471532881
  · exact prTwo (by decide) (by decide) pr23p41545445957 pr23p4447 pr23p9319789

end JDN
end
