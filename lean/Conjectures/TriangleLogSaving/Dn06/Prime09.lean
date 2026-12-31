import Conjectures.TriangleLogSaving.Dn06.ColumnSpec

open Finset DN03
open scoped Classical
noncomputable section
namespace JDN


private lemma pr09p4373 : Nat.Prime 4373 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,1093]},
    .lucas {root := 5, primeFactors := [2,3,7,13]}])

private lemma pr09p4451 : Nat.Prime 4451 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,89]}])

private lemma pr09p5641 : Nat.Prime 5641 := by
  primality (cert := .witnesses [.lucas {root := 14, primeFactors := [2,3,5,47]}])

private lemma pr09p11059 : Nat.Prime 11059 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,19,97]}])

private lemma pr09p14419 : Nat.Prime 14419 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,89]}])

private lemma pr09p60017 : Nat.Prime 60017 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,11,31]}])

private lemma pr09p102191 : Nat.Prime 102191 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,5,11,929]}])

private lemma pr09p130073 : Nat.Prime 130073 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,71,229]}])

private lemma pr09p183979 : Nat.Prime 183979 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,3407]},
    .lucas {root := 5, primeFactors := [2,13,131]}])

private lemma pr09p381523 : Nat.Prime 381523 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,63587]},
    .lucas {root := 2, primeFactors := [2,31793]},
    .lucas {root := 3, primeFactors := [2,1987]},
    .lucas {root := 2, primeFactors := [2,3,331]}])

private lemma pr09p644519 : Nat.Prime 644519 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,7,19,2423]},
    .lucas {root := 5, primeFactors := [2,7,173]}])

private lemma pr09p2080961 : Nat.Prime 2080961 := by
  primality (cert := .witnesses [.lucas {root := 21, primeFactors := [2,5,7,929]}])

private lemma pr09p3425069 : Nat.Prime 3425069 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,23,59,631]}])

private lemma pr09p5478509 : Nat.Prime 5478509 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,23,47,181]}])

private lemma pr09p5557169 : Nat.Prime 5557169 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,23,15101]},
    .lucas {root := 2, primeFactors := [2,5,151]}])

private lemma pr09p5726293 : Nat.Prime 5726293 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,11,13,47,71]}])

private lemma pr09p23031807857 : Nat.Prime 23031807857 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,193,7458487]},
    .lucas {root := 5, primeFactors := [2,3,7,23,1103]},
    .lucas {root := 5, primeFactors := [2,19,29]}])

private lemma pr09p31708528021 : Nat.Prime 31708528021 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,13,2203,6151]},
    .lucas {root := 5, primeFactors := [2,3,367]},
    .lucas {root := 3, primeFactors := [2,3,5,41]}])

private lemma pr09p32014648091 : Nat.Prime 32014648091 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,79,149,211,1289]},
    .lucas {root := 6, primeFactors := [2,7,23]}])

private lemma pr09p36978945461 : Nat.Prime 36978945461 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,1848947273]},
    .lucas {root := 3, primeFactors := [2,231118409]},
    .lucas {root := 3, primeFactors := [2,97,297833]},
    .lucas {root := 3, primeFactors := [2,59,631]}])

private lemma pr09p44002330747 : Nat.Prime 44002330747 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,11,60609271]},
    .lucas {root := 3, primeFactors := [2,3,5,2020309]},
    .lucas {root := 2, primeFactors := [2,3,19,8861]},
    .lucas {root := 2, primeFactors := [2,5,443]}])

private lemma pr09p44308450817 : Nat.Prime 44308450817 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,7,12362849]},
    .lucas {root := 3, primeFactors := [2,386339]},
    .lucas {root := 2, primeFactors := [2,29,6661]},
    .lucas {root := 6, primeFactors := [2,3,5,37]}])

private lemma pr09p45112709569 : Nat.Prime 45112709569 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,3,234962029]},
    .lucas {root := 2, primeFactors := [2,3,7,347,2687]},
    .lucas {root := 5, primeFactors := [2,17,79]}])

private lemma pr09p46011602179 : Nat.Prime 46011602179 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,17,50121571]},
    .lucas {root := 2, primeFactors := [2,3,5,29,53,1087]},
    .lucas {root := 3, primeFactors := [2,3,181]}])

private lemma pr09p50975899549 : Nat.Prime 50975899549 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,43,14112929]},
    .lucas {root := 3, primeFactors := [2,441029]},
    .lucas {root := 2, primeFactors := [2,7,19,829]}])

private lemma pr09p51282019619 : Nat.Prime 51282019619 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,10151,2525959]},
    .lucas {root := 7, primeFactors := [2,5,7,29]},
    .lucas {root := 3, primeFactors := [2,3,29,1613]},
    .lucas {root := 3, primeFactors := [2,13,31]}])

private lemma pr09p52086278371 : Nat.Prime 52086278371 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,7,193,1285129]},
    .lucas {root := 7, primeFactors := [2,3,13,1373]},
    .lucas {root := 2, primeFactors := [2,7]}])

private lemma pr09p52985170981 : Nat.Prime 52985170981 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,3,5,7,73,27431]},
    .lucas {root := 17, primeFactors := [2,5,13,211]}])

private lemma pr09p57949468351 : Nat.Prime 57949468351 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,139,2779351]},
    .lucas {root := 3, primeFactors := [2,3,5,7,2647]},
    .lucas {root := 3, primeFactors := [2,3,7]}])

private lemma pr09p58255588421 : Nat.Prime 58255588421 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,809,3600469]},
    .lucas {root := 6, primeFactors := [2,3,103,971]}])

private lemma pr09p59059847173 : Nat.Prime 59059847173 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,223,4597,4801]},
    .lucas {root := 5, primeFactors := [2,3,383]},
    .lucas {root := 7, primeFactors := [2,3,5]}])

private lemma pr09p59958739783 : Nat.Prime 59958739783 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,229,1531,3167]},
    .lucas {root := 2, primeFactors := [2,3,5,17]},
    .lucas {root := 5, primeFactors := [2,1583]},
    .lucas {root := 5, primeFactors := [2,7,113]}])

lemma mem1142085473 : 1142085473 ∈ A := by
  refine prColumn 1142085473 0 14419 0 (by decide) ?_ ?_ ?_
  · exact prZero (by decide) pr09p59958739783 pr09p23031807857
  · exact prTwo (by decide) (by decide) pr09p52985170981 pr09p14419 pr09p2080961
  · exact prZero (by decide) pr09p46011602179 pr09p36978945461

lemma mem1591531778 : 1591531778 ∈ A := by
  refine prColumn 1591531778 130073 5641 11059 (by decide) ?_ ?_ ?_
  · exact prTwo (by decide) (by decide) pr09p59059847173 pr09p130073 pr09p183979
  · exact prTwo (by decide) (by decide) pr09p52086278371 pr09p5641 pr09p5478509
  · exact prTwo (by decide) (by decide) pr09p45112709569 pr09p11059 pr09p3425069

lemma mem1993661154 : 1993661154 ∈ A := by
  refine prColumn 1993661154 4451 0 60017 (by decide) ?_ ?_ ?_
  · exact prTwo (by decide) (by decide) pr09p58255588421 pr09p4451 pr09p5557169
  · exact prZero (by decide) pr09p51282019619 pr09p31708528021
  · exact prTwo (by decide) (by decide) pr09p44308450817 pr09p60017 pr09p644519

lemma mem2146721189 : 2146721189 ∈ A := by
  refine prColumn 2146721189 4373 0 102191 (by decide) ?_ ?_ ?_
  · exact prTwo (by decide) (by decide) pr09p57949468351 pr09p4373 pr09p5726293
  · exact prZero (by decide) pr09p50975899549 pr09p32014648091
  · exact prTwo (by decide) (by decide) pr09p44002330747 pr09p102191 pr09p381523

end JDN
end
