import Conjectures.TriangleLogSaving.Dn06.ColumnSpec

open Finset DN03
open scoped Classical
noncomputable section
namespace JDN


private lemma pr05p4547 : Nat.Prime 4547 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,2273]},
    .lucas {root := 3, primeFactors := [2,71]}])

private lemma pr05p5107 : Nat.Prime 5107 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,23,37]}])

private lemma pr05p6481 : Nat.Prime 6481 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5]}])

private lemma pr05p16127 : Nat.Prime 16127 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,11,733]}])

private lemma pr05p141719 : Nat.Prime 141719 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,59,1201]},
    .lucas {root := 11, primeFactors := [2,3,5]}])

private lemma pr05p147571 : Nat.Prime 147571 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,4919]},
    .lucas {root := 13, primeFactors := [2,2459]},
    .lucas {root := 2, primeFactors := [2,1229]},
    .lucas {root := 2, primeFactors := [2,307]}])

private lemma pr05p2161639 : Nat.Prime 2161639 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,120091]},
    .lucas {root := 3, primeFactors := [2,3,5,4003]},
    .lucas {root := 2, primeFactors := [2,3,23,29]}])

private lemma pr05p5378993 : Nat.Prime 5378993 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,227,1481]},
    .lucas {root := 3, primeFactors := [2,5,37]}])

private lemma pr05p6841379 : Nat.Prime 6841379 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,17,311,647]}])

private lemma pr05p7660729 : Nat.Prime 7660729 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,103,1033]},
    .lucas {root := 5, primeFactors := [2,3,43]}])

private lemma pr05p20886197159 : Nat.Prime 20886197159 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,10443098579]},
    .lucas {root := 2, primeFactors := [2,11,7841,60539]},
    .lucas {root := 12, primeFactors := [2,5,7]},
    .lucas {root := 2, primeFactors := [2,30269]},
    .lucas {root := 3, primeFactors := [2,7,23,47]}])

private lemma pr05p20914116029 : Nat.Prime 20914116029 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13,402194539]},
    .lucas {root := 2, primeFactors := [2,3,7448047]},
    .lucas {root := 3, primeFactors := [2,3,1241341]},
    .lucas {root := 18, primeFactors := [2,3,5,17,1217]},
    .lucas {root := 3, primeFactors := [2,19]}])

private lemma pr05p20991784949 : Nat.Prime 20991784949 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,197,26639321]},
    .lucas {root := 3, primeFactors := [2,5,665983]},
    .lucas {root := 3, primeFactors := [2,3,4111]},
    .lucas {root := 12, primeFactors := [2,3,5,137]}])

private lemma pr05p27859765961 : Nat.Prime 27859765961 := by
  primality (cert := .witnesses [.lucas {root := 12, primeFactors := [2,5,13,53576473]},
    .lucas {root := 5, primeFactors := [2,3,2232353]},
    .lucas {root := 3, primeFactors := [2,69761]},
    .lucas {root := 3, primeFactors := [2,5,109]}])

private lemma pr05p27887183351 : Nat.Prime 27887183351 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,5,13,17,2523727]},
    .lucas {root := 3, primeFactors := [2,3,140207]},
    .lucas {root := 5, primeFactors := [2,11,6373]},
    .lucas {root := 2, primeFactors := [2,3,59]}])

private lemma pr05p27887684831 : Nat.Prime 27887684831 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,5,43,149,281,1549]},
    .lucas {root := 2, primeFactors := [2,3,43]}])

private lemma pr05p27965353751 : Nat.Prime 27965353751 := by
  primality (cert := .witnesses [.lucas {root := 22, primeFactors := [2,5,22372283]},
    .lucas {root := 2, primeFactors := [2,29,47,283]}])

private lemma pr05p48051625087 : Nat.Prime 48051625087 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,83,2837,3779]},
    .lucas {root := 2, primeFactors := [2,709]},
    .lucas {root := 2, primeFactors := [2,1889]},
    .lucas {root := 3, primeFactors := [2,59]}])

private lemma pr05p48129294007 : Nat.Prime 48129294007 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,2477,1079471]},
    .lucas {root := 2, primeFactors := [2,619]},
    .lucas {root := 17, primeFactors := [2,5,7,2203]},
    .lucas {root := 5, primeFactors := [2,3,367]}])

private lemma pr05p48129795487 : Nat.Prime 48129795487 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,99032501]},
    .lucas {root := 2, primeFactors := [2,5,7,5659]},
    .lucas {root := 2, primeFactors := [2,3,23,41]}])

private lemma pr05p48157212877 : Nat.Prime 48157212877 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,17,236064769]},
    .lucas {root := 7, primeFactors := [2,3,19211]},
    .lucas {root := 6, primeFactors := [2,5,17,113]}])

private lemma pr05p55025193889 : Nat.Prime 55025193889 := by
  primality (cert := .witnesses [.lucas {root := 22, primeFactors := [2,3,7,131,199,349]}])

private lemma pr05p55102862809 : Nat.Prime 55102862809 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,7,109331077]},
    .lucas {root := 2, primeFactors := [2,3,9110923]},
    .lucas {root := 2, primeFactors := [2,3,1013,1499]},
    .lucas {root := 2, primeFactors := [2,7,107]}])

private lemma pr05p55103364289 : Nat.Prime 55103364289 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,7,439,1153]},
    .lucas {root := 5, primeFactors := [2,3]}])

private lemma pr05p55130781679 : Nat.Prime 55130781679 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,97,13532347]},
    .lucas {root := 2, primeFactors := [2,3,103,811]}])

private lemma pr05p61998762691 : Nat.Prime 61998762691 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,5,10357,22171]},
    .lucas {root := 2, primeFactors := [2,3,863]},
    .lucas {root := 2, primeFactors := [2,3,5,739]}])

private lemma pr05p62076431611 : Nat.Prime 62076431611 := by
  primality (cert := .witnesses [.lucas {root := 12, primeFactors := [2,3,5,689738129]},
    .lucas {root := 3, primeFactors := [2,307,140419]},
    .lucas {root := 2, primeFactors := [2,3,29,269]}])

private lemma pr05p62076933091 : Nat.Prime 62076933091 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,25546063]},
    .lucas {root := 6, primeFactors := [2,3,4257677]},
    .lucas {root := 2, primeFactors := [2,59,18041]},
    .lucas {root := 3, primeFactors := [2,5,11,41]}])

private lemma pr05p62104350481 : Nat.Prime 62104350481 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,258768127]},
    .lucas {root := 3, primeFactors := [2,3,14376007]},
    .lucas {root := 23, primeFactors := [2,3,798667]},
    .lucas {root := 2, primeFactors := [2,3,11,12101]},
    .lucas {root := 3, primeFactors := [2,5,11]}])

lemma mem69280124 : 69280124 ∈ A := by
  refine prColumn 69280124 0 0 4547 (by decide) ?_ ?_ ?_
  · exact prZero (by decide) pr05p62104350481 pr05p20886197159
  · exact prZero (by decide) pr05p55130781679 pr05p27859765961
  · exact prTwo (by decide) (by decide) pr05p48157212877 pr05p4547 pr05p7660729

lemma mem82988819 : 82988819 ∈ A := by
  refine prColumn 82988819 141719 0 16127 (by decide) ?_ ?_ ?_
  · exact prTwo (by decide) (by decide) pr05p62076933091 pr05p141719 pr05p147571
  · exact prZero (by decide) pr05p55103364289 pr05p27887183351
  · exact prTwo (by decide) (by decide) pr05p48129795487 pr05p16127 pr05p2161639

lemma mem83239559 : 83239559 ∈ A := by
  refine prColumn 83239559 0 0 6481 (by decide) ?_ ?_ ?_
  · exact prZero (by decide) pr05p62076431611 pr05p20914116029
  · exact prZero (by decide) pr05p55102862809 pr05p27887684831
  · exact prTwo (by decide) (by decide) pr05p48129294007 pr05p6481 pr05p5378993

lemma mem122074019 : 122074019 ∈ A := by
  refine prColumn 122074019 0 0 5107 (by decide) ?_ ?_ ?_
  · exact prZero (by decide) pr05p61998762691 pr05p20991784949
  · exact prZero (by decide) pr05p55025193889 pr05p27965353751
  · exact prTwo (by decide) (by decide) pr05p48051625087 pr05p5107 pr05p6841379

end JDN
end
