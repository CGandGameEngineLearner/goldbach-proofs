import Conjectures.TriangleLogSaving.Dn06.ColumnSpec

open Finset DN03
open scoped Classical
noncomputable section
namespace JDN


private lemma pr03p5479 : Nat.Prime 5479 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,11,83]}])

private lemma pr03p5653 : Nat.Prime 5653 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,157]}])

private lemma pr03p5659 : Nat.Prime 5659 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,23,41]}])

private lemma pr03p8059 : Nat.Prime 8059 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,17,79]}])

private lemma pr03p11821 : Nat.Prime 11821 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,197]}])

private lemma pr03p41519 : Nat.Prime 41519 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,20759]},
    .lucas {root := 7, primeFactors := [2,97,107]}])

private lemma pr03p163181 : Nat.Prime 163181 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,41,199]}])

private lemma pr03p213023 : Nat.Prime 213023 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,43,2477]},
    .lucas {root := 2, primeFactors := [2,619]}])

private lemma pr03p501341 : Nat.Prime 501341 := by
  primality (cert := .witnesses [.lucas {root := 14, primeFactors := [2,5,7,3581]},
    .lucas {root := 2, primeFactors := [2,5,179]}])

private lemma pr03p1760779 : Nat.Prime 1760779 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,3623]},
    .lucas {root := 5, primeFactors := [2,1811]},
    .lucas {root := 6, primeFactors := [2,5,181]}])

private lemma pr03p3450149 : Nat.Prime 3450149 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13,43,1543]},
    .lucas {root := 5, primeFactors := [2,3,257]}])

private lemma pr03p6142837 : Nat.Prime 6142837 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,31,337]}])

private lemma pr03p6153041 : Nat.Prime 6153041 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,76913]},
    .lucas {root := 3, primeFactors := [2,11,19,23]}])

private lemma pr03p6347567 : Nat.Prime 6347567 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,1481,2143]},
    .lucas {root := 3, primeFactors := [2,5,37]},
    .lucas {root := 3, primeFactors := [2,3,7,17]}])

private lemma pr03p20831181989 : Nat.Prime 20831181989 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,67,77728291]},
    .lucas {root := 2, primeFactors := [2,3,5,2590943]},
    .lucas {root := 5, primeFactors := [2,523,2477]},
    .lucas {root := 2, primeFactors := [2,619]}])

private lemma pr03p20836003169 : Nat.Prime 20836003169 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,1601,406699]},
    .lucas {root := 3, primeFactors := [2,5]},
    .lucas {root := 2, primeFactors := [2,3,67783]},
    .lucas {root := 3, primeFactors := [2,3,11,13,79]}])

private lemma pr03p27787737361 : Nat.Prime 27787737361 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,29,107,37313]},
    .lucas {root := 3, primeFactors := [2,11,53]}])

private lemma pr03p27788745781 : Nat.Prime 27788745781 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,5,6577,23473]},
    .lucas {root := 5, primeFactors := [2,3,137]},
    .lucas {root := 5, primeFactors := [2,3,163]}])

private lemma pr03p27809571971 : Nat.Prime 27809571971 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,20327,136811]},
    .lucas {root := 5, primeFactors := [2,10163]},
    .lucas {root := 2, primeFactors := [2,5081]},
    .lucas {root := 3, primeFactors := [2,5,127]},
    .lucas {root := 2, primeFactors := [2,5,13681]},
    .lucas {root := 22, primeFactors := [2,3,5,19]}])

private lemma pr03p48207406867 : Nat.Prime 48207406867 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,8034567811]},
    .lucas {root := 3, primeFactors := [2,3,5,19,79,113,1579]},
    .lucas {root := 3, primeFactors := [2,3,263]}])

private lemma pr03p48212228047 : Nat.Prime 48212228047 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,25423,316067]},
    .lucas {root := 3, primeFactors := [2,3,19,223]},
    .lucas {root := 2, primeFactors := [2,23,6871]},
    .lucas {root := 3, primeFactors := [2,3,5,229]}])

private lemma pr03p48228233057 : Nat.Prime 48228233057 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,263,1013,5657]},
    .lucas {root := 3, primeFactors := [2,7,101]}])

private lemma pr03p48229241477 : Nat.Prime 48229241477 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13,10259,90407]},
    .lucas {root := 2, primeFactors := [2,23,223]},
    .lucas {root := 5, primeFactors := [2,17,2659]},
    .lucas {root := 2, primeFactors := [2,3,443]}])

private lemma pr03p55180975669 : Nat.Prime 55180975669 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,7,13,167,302587]},
    .lucas {root := 2, primeFactors := [2,3,29,37,47]}])

private lemma pr03p55185796849 : Nat.Prime 55185796849 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,7,13,17,29,523]}])

private lemma pr03p55201801859 : Nat.Prime 55201801859 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,3942985847]},
    .lucas {root := 5, primeFactors := [2,1971492923]},
    .lucas {root := 2, primeFactors := [2,7,140820923]},
    .lucas {root := 2, primeFactors := [2,11,6400951]},
    .lucas {root := 3, primeFactors := [2,3,5,139,307]}])

private lemma pr03p55202810279 : Nat.Prime 55202810279 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,7,11,17,23,29,101,313]}])

private lemma pr03p62154544471 : Nat.Prime 62154544471 := by
  primality (cert := .witnesses [.lucas {root := 12, primeFactors := [2,3,5,2251,920399]},
    .lucas {root := 7, primeFactors := [2,3,5]},
    .lucas {root := 7, primeFactors := [2,19,53,457]}])

private lemma pr03p62159365651 : Nat.Prime 62159365651 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,211,223,8807]},
    .lucas {root := 5, primeFactors := [2,7,17,37]}])

private lemma pr03p62175370661 : Nat.Prime 62175370661 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,13,239136041]},
    .lucas {root := 6, primeFactors := [2,5,11,13,97,431]}])

private lemma pr03p62176379081 : Nat.Prime 62176379081 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,1554409477]},
    .lucas {root := 7, primeFactors := [2,3,6571]},
    .lucas {root := 3, primeFactors := [2,3,5,73]}])

lemma mem33265824 : 33265824 ∈ A := by
  refine prColumn 33265824 11821 0 163181 (by decide) ?_ ?_ ?_
  · exact prTwo (by decide) (by decide) pr03p62176379081 pr03p11821 pr03p1760779
  · exact prZero (by decide) pr03p55202810279 pr03p27787737361
  · exact prTwo (by decide) (by decide) pr03p48229241477 pr03p163181 pr03p213023

lemma mem33770034 : 33770034 ∈ A := by
  refine prColumn 33770034 41519 0 5659 (by decide) ?_ ?_ ?_
  · exact prTwo (by decide) (by decide) pr03p62175370661 pr03p41519 pr03p501341
  · exact prZero (by decide) pr03p55201801859 pr03p27788745781
  · exact prTwo (by decide) (by decide) pr03p48228233057 pr03p5659 pr03p6142837

lemma mem41772539 : 41772539 ∈ A := by
  refine prColumn 41772539 0 8059 5479 (by decide) ?_ ?_ ?_
  · exact prZero (by decide) pr03p62159365651 pr03p20831181989
  · exact prTwo (by decide) (by decide) pr03p55185796849 pr03p8059 pr03p3450149
  · exact prTwo (by decide) (by decide) pr03p48212228047 pr03p5479 pr03p6347567

lemma mem44183129 : 44183129 ∈ A := by
  refine prColumn 44183129 0 0 5653 (by decide) ?_ ?_ ?_
  · exact prZero (by decide) pr03p62154544471 pr03p20836003169
  · exact prZero (by decide) pr03p55180975669 pr03p27809571971
  · exact prTwo (by decide) (by decide) pr03p48207406867 pr03p5653 pr03p6153041

end JDN
end
