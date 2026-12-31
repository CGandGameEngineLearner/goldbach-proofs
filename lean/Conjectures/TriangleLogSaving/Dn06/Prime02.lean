import Conjectures.TriangleLogSaving.Dn06.ColumnSpec

open Finset DN03
open scoped Classical
noncomputable section
namespace JDN


private lemma pr02p4373 : Nat.Prime 4373 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,1093]},
    .lucas {root := 5, primeFactors := [2,3,7,13]}])

private lemma pr02p4951 : Nat.Prime 4951 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,11]}])

private lemma pr02p5237 : Nat.Prime 5237 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,11,17]}])

private lemma pr02p5501 : Nat.Prime 5501 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,11]}])

private lemma pr02p6133 : Nat.Prime 6133 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,7,73]}])

private lemma pr02p3777049 : Nat.Prime 3777049 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,11,19,251]}])

private lemma pr02p5661941 : Nat.Prime 5661941 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,283097]},
    .lucas {root := 3, primeFactors := [2,11,3217]},
    .lucas {root := 5, primeFactors := [2,3,67]}])

private lemma pr02p6348997 : Nat.Prime 6348997 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,58787]},
    .lucas {root := 2, primeFactors := [2,7,13,17,19]}])

private lemma pr02p6632519 : Nat.Prime 6632519 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3316259]},
    .lucas {root := 2, primeFactors := [2,11,17,8867]},
    .lucas {root := 2, primeFactors := [2,11,13,31]}])

private lemma pr02p7012333 : Nat.Prime 7012333 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,23,941]}])

private lemma pr02p20770923079 : Nat.Prime 20770923079 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,1153940171]},
    .lucas {root := 2, primeFactors := [2,5,115394017]},
    .lucas {root := 15, primeFactors := [2,3,29,181,229]}])

private lemma pr02p20787364399 : Nat.Prime 20787364399 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,359,2039,4733]},
    .lucas {root := 7, primeFactors := [2,1019]},
    .lucas {root := 5, primeFactors := [2,7,13]}])

private lemma pr02p20790595079 : Nat.Prime 20790595079 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,11,945027049]},
    .lucas {root := 11, primeFactors := [2,3,7,73,251,307]}])

private lemma pr02p27744491881 : Nat.Prime 27744491881 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,3,5,7,601,2617]},
    .lucas {root := 5, primeFactors := [2,3,109]}])

private lemma pr02p27751115351 : Nat.Prime 27751115351 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,5,7,17,53,88001]},
    .lucas {root := 6, primeFactors := [2,5,11]}])

private lemma pr02p27760933201 : Nat.Prime 27760933201 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,3,5,7,11,13,191]}])

private lemma pr02p34737732683 : Nat.Prime 34737732683 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,31,560286011]},
    .lucas {root := 2, primeFactors := [2,5,103,543967]},
    .lucas {root := 6, primeFactors := [2,3,17,5333]},
    .lucas {root := 2, primeFactors := [2,31,43]}])

private lemma pr02p48252814957 : Nat.Prime 48252814957 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,67,20005313]},
    .lucas {root := 3, primeFactors := [2,312583]},
    .lucas {root := 6, primeFactors := [2,3,59,883]}])

private lemma pr02p48256045637 : Nat.Prime 48256045637 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,157,233,329789]},
    .lucas {root := 2, primeFactors := [2,29,2843]},
    .lucas {root := 2, primeFactors := [2,7,29]}])

private lemma pr02p48265863487 : Nat.Prime 48265863487 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,131,4549,13499]},
    .lucas {root := 6, primeFactors := [2,3,379]},
    .lucas {root := 6, primeFactors := [2,17,397]}])

private lemma pr02p48272486957 : Nat.Prime 48272486957 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,1361,8867099]},
    .lucas {root := 3, primeFactors := [2,5,17]},
    .lucas {root := 2, primeFactors := [2,17,23,29]}])

private lemma pr02p55226383759 : Nat.Prime 55226383759 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,7,13,43,784087]},
    .lucas {root := 5, primeFactors := [2,3,130681]},
    .lucas {root := 7, primeFactors := [2,3,5,11]}])

private lemma pr02p55229614439 : Nat.Prime 55229614439 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,347,673,118249]},
    .lucas {root := 17, primeFactors := [2,3,13,379]}])

private lemma pr02p55239432289 : Nat.Prime 55239432289 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,575410753]},
    .lucas {root := 13, primeFactors := [2,3,7,142711]},
    .lucas {root := 3, primeFactors := [2,3,5,67,71]}])

private lemma pr02p55246055759 : Nat.Prime 55246055759 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,27623027879]},
    .lucas {root := 13, primeFactors := [2,20147,685537]},
    .lucas {root := 6, primeFactors := [2,7,1439]},
    .lucas {root := 7, primeFactors := [2,719]},
    .lucas {root := 5, primeFactors := [2,3,37,193]}])

private lemma pr02p62199952561 : Nat.Prime 62199952561 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,3251,26573]},
    .lucas {root := 6, primeFactors := [2,5,13]},
    .lucas {root := 2, primeFactors := [2,7,13,73]}])

private lemma pr02p62203183241 : Nat.Prime 62203183241 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,11,67,1117,1889]},
    .lucas {root := 2, primeFactors := [2,3,31]},
    .lucas {root := 3, primeFactors := [2,59]}])

private lemma pr02p62213001091 : Nat.Prime 62213001091 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,83,24985141]},
    .lucas {root := 2, primeFactors := [2,3,5,416419]},
    .lucas {root := 3, primeFactors := [2,3,69403]},
    .lucas {root := 14, primeFactors := [2,3,43,269]}])

private lemma pr02p62219624561 : Nat.Prime 62219624561 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,777745307]},
    .lucas {root := 2, primeFactors := [2,13,29913281]},
    .lucas {root := 7, primeFactors := [2,5,93479]},
    .lucas {root := 7, primeFactors := [2,7,11,607]}])

lemma mem11643084 : 11643084 ∈ A := by
  refine prColumn 11643084 0 0 4951 (by decide) ?_ ?_ ?_
  · exact prZero (by decide) pr02p62219624561 pr02p20770923079
  · exact prZero (by decide) pr02p55246055759 pr02p27744491881
  · exact prTwo (by decide) (by decide) pr02p48272486957 pr02p4951 pr02p7012333

lemma mem14954819 : 14954819 ∈ A := by
  refine prColumn 14954819 5501 0 6133 (by decide) ?_ ?_ ?_
  · exact prTwo (by decide) (by decide) pr02p62213001091 pr02p5501 pr02p3777049
  · exact prZero (by decide) pr02p55239432289 pr02p27751115351
  · exact prTwo (by decide) (by decide) pr02p48265863487 pr02p6133 pr02p5661941

lemma mem19863744 : 19863744 ∈ A := by
  refine prColumn 19863744 0 0 5237 (by decide) ?_ ?_ ?_
  · exact prZero (by decide) pr02p62203183241 pr02p20787364399
  · exact prZero (by decide) pr02p55229614439 pr02p27760933201
  · exact prTwo (by decide) (by decide) pr02p48256045637 pr02p5237 pr02p6632519

lemma mem21479084 : 21479084 ∈ A := by
  refine prColumn 21479084 0 4373 0 (by decide) ?_ ?_ ?_
  · exact prZero (by decide) pr02p62199952561 pr02p20790595079
  · exact prTwo (by decide) (by decide) pr02p55226383759 pr02p4373 pr02p6348997
  · exact prZero (by decide) pr02p48252814957 pr02p34737732683

end JDN
end
