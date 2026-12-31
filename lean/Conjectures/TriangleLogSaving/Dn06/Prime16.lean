import Conjectures.TriangleLogSaving.Dn06.ColumnSpec

open Finset DN03
open scoped Classical
noncomputable section
namespace JDN


private lemma pr16p4391 : Nat.Prime 4391 := by
  primality (cert := .witnesses [.lucas {root := 14, primeFactors := [2,5,439]}])

private lemma pr16p4451 : Nat.Prime 4451 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,89]}])

private lemma pr16p4969 : Nat.Prime 4969 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,23]}])

private lemma pr16p5179 : Nat.Prime 5179 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,863]}])

private lemma pr16p6311 : Nat.Prime 6311 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,5,631]}])

private lemma pr16p10771 : Nat.Prime 10771 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,359]}])

private lemma pr16p3808001 : Nat.Prime 3808001 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,7,17]}])

private lemma pr16p5447543 : Nat.Prime 5447543 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,2723771]},
    .lucas {root := 6, primeFactors := [2,5,7,167,233]}])

private lemma pr16p6083087 : Nat.Prime 6083087 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,23,132241]},
    .lucas {root := 11, primeFactors := [2,3,5,19,29]}])

private lemma pr16p6500231 : Nat.Prime 6500231 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,5,11,59093]},
    .lucas {root := 3, primeFactors := [2,11,17,79]}])

private lemma pr16p6565411 : Nat.Prime 6565411 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,72949]},
    .lucas {root := 2, primeFactors := [2,3,6079]},
    .lucas {root := 17, primeFactors := [2,3,1013]}])

private lemma pr16p9327863 : Nat.Prime 9327863 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,4663931]},
    .lucas {root := 2, primeFactors := [2,5,19,24547]},
    .lucas {root := 2, primeFactors := [2,3,4091]},
    .lucas {root := 2, primeFactors := [2,5,409]}])

private lemma pr16p27011508829 : Nat.Prime 27011508829 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,17,2221,59617]},
    .lucas {root := 2, primeFactors := [2,3,5,37]},
    .lucas {root := 7, primeFactors := [2,3,23]}])

private lemma pr16p27028694767 : Nat.Prime 27028694767 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,23,195860107]},
    .lucas {root := 3, primeFactors := [2,3,13,93001]},
    .lucas {root := 14, primeFactors := [2,3,5,31]}])

private lemma pr16p33985077631 : Nat.Prime 33985077631 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,7,103,1571201]},
    .lucas {root := 3, primeFactors := [2,5,491]}])

private lemma pr16p34042409969 : Nat.Prime 34042409969 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,17,17879417]},
    .lucas {root := 3, primeFactors := [2,2234927]},
    .lucas {root := 5, primeFactors := [2,1117463]},
    .lucas {root := 5, primeFactors := [2,558731]},
    .lucas {root := 2, primeFactors := [2,5,59,947]}])

private lemma pr16p34049389039 : Nat.Prime 34049389039 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,2339,346601]},
    .lucas {root := 2, primeFactors := [2,7,167]},
    .lucas {root := 3, primeFactors := [2,5,1733]},
    .lucas {root := 2, primeFactors := [2,433]}])

private lemma pr16p40975832371 : Nat.Prime 40975832371 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,11,389,319201]},
    .lucas {root := 23, primeFactors := [2,3,5,7,19]}])

private lemma pr16p41967589799 : Nat.Prime 41967589799 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,20983794899]},
    .lucas {root := 2, primeFactors := [2,11,83,409,28097]},
    .lucas {root := 3, primeFactors := [2,439]}])

private lemma pr16p41974568869 : Nat.Prime 41974568869 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,271,12907309]},
    .lucas {root := 2, primeFactors := [2,3,19,56611]},
    .lucas {root := 26, primeFactors := [2,3,5,17,37]}])

private lemma pr16p42014715269 : Nat.Prime 42014715269 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,2281,4604857]},
    .lucas {root := 7, primeFactors := [2,3,5,19]},
    .lucas {root := 7, primeFactors := [2,3,313,613]}])

private lemma pr16p42031901207 : Nat.Prime 42031901207 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,379,55451057]},
    .lucas {root := 3, primeFactors := [2,3465691]},
    .lucas {root := 2, primeFactors := [2,3,5,115523]},
    .lucas {root := 2, primeFactors := [2,11,59,89]}])

private lemma pr16p48941158601 : Nat.Prime 48941158601 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,2731,89603]},
    .lucas {root := 3, primeFactors := [2,3,5,7,13]},
    .lucas {root := 2, primeFactors := [2,71,631]}])

private lemma pr16p48948137671 : Nat.Prime 48948137671 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,331,1667,2957]},
    .lucas {root := 2, primeFactors := [2,7,17]},
    .lucas {root := 2, primeFactors := [2,739]}])

private lemma pr16p48988284071 : Nat.Prime 48988284071 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,5,11,83,149,36011]},
    .lucas {root := 2, primeFactors := [2,5,13,277]}])

private lemma pr16p49005470009 : Nat.Prime 49005470009 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,11,389,1431569]},
    .lucas {root := 3, primeFactors := [2,131,683]}])

private lemma pr16p55914727403 : Nat.Prime 55914727403 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,27957363701]},
    .lucas {root := 2, primeFactors := [2,5,7,2143,18637]},
    .lucas {root := 3, primeFactors := [2,3,7,17]},
    .lucas {root := 2, primeFactors := [2,3,1553]},
    .lucas {root := 3, primeFactors := [2,97]}])

private lemma pr16p55921706473 : Nat.Prime 55921706473 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,179,13017157]},
    .lucas {root := 5, primeFactors := [2,3,61,17783]},
    .lucas {root := 5, primeFactors := [2,17,523]}])

private lemma pr16p55961852873 : Nat.Prime 55961852873 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,14251,490859]},
    .lucas {root := 3, primeFactors := [2,3,5,19]},
    .lucas {root := 2, primeFactors := [2,17,14437]},
    .lucas {root := 5, primeFactors := [2,3,401]}])

private lemma pr16p55979038811 : Nat.Prime 55979038811 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,41,136534241]},
    .lucas {root := 6, primeFactors := [2,5,853339]},
    .lucas {root := 3, primeFactors := [2,3,142223]},
    .lucas {root := 5, primeFactors := [2,17,47,89]}])

lemma mem3131935959 : 3131935959 ∈ A := by
  refine prColumn 3131935959 0 0 4391 (by decide) ?_ ?_ ?_
  · exact prZero (by decide) pr16p55979038811 pr16p27011508829
  · exact prZero (by decide) pr16p49005470009 pr16p33985077631
  · exact prTwo (by decide) (by decide) pr16p42031901207 pr16p4391 pr16p9327863

lemma mem3140528928 : 3140528928 ∈ A := by
  refine prColumn 3140528928 0 5179 0 (by decide) ?_ ?_ ?_
  · exact prZero (by decide) pr16p55961852873 pr16p27028694767
  · exact prTwo (by decide) (by decide) pr16p48988284071 pr16p5179 pr16p6565411
  · exact prZero (by decide) pr16p42014715269 pr16p40975832371

lemma mem3160602128 : 3160602128 ∈ A := by
  refine prColumn 3160602128 4969 0 10771 (by decide) ?_ ?_ ?_
  · exact prTwo (by decide) (by decide) pr16p55921706473 pr16p4969 pr16p5447543
  · exact prZero (by decide) pr16p48948137671 pr16p34042409969
  · exact prTwo (by decide) (by decide) pr16p41974568869 pr16p10771 pr16p3808001

lemma mem3164091663 : 3164091663 ∈ A := by
  refine prColumn 3164091663 4451 0 6311 (by decide) ?_ ?_ ?_
  · exact prTwo (by decide) (by decide) pr16p55914727403 pr16p4451 pr16p6083087
  · exact prZero (by decide) pr16p48941158601 pr16p34049389039
  · exact prTwo (by decide) (by decide) pr16p41967589799 pr16p6311 pr16p6500231

end JDN
end
