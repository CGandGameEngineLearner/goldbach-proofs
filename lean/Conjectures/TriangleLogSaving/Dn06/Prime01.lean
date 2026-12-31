import Conjectures.TriangleLogSaving.Dn06.ColumnSpec

open Finset DN03
open scoped Classical
noncomputable section
namespace JDN


private lemma pr01p4643 : Nat.Prime 4643 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,11,211]}])

private lemma pr01p5059 : Nat.Prime 5059 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,281]}])

private lemma pr01p5563 : Nat.Prime 5563 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,103]}])

private lemma pr01p5849 : Nat.Prime 5849 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,17,43]}])

private lemma pr01p7529 : Nat.Prime 7529 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,941]}])

private lemma pr01p34319 : Nat.Prime 34319 := by
  primality (cert := .witnesses [.lucas {root := 19, primeFactors := [2,17159]},
    .lucas {root := 7, primeFactors := [2,23,373]}])

private lemma pr01p808349 : Nat.Prime 808349 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,202087]},
    .lucas {root := 3, primeFactors := [2,3,103,109]}])

private lemma pr01p2758141 : Nat.Prime 2758141 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,7,11,199]}])

private lemma pr01p5934197 : Nat.Prime 5934197 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,1483549]},
    .lucas {root := 10, primeFactors := [2,3,11,11239]},
    .lucas {root := 3, primeFactors := [2,3,1873]},
    .lucas {root := 10, primeFactors := [2,3,13]}])

private lemma pr01p6240011 : Nat.Prime 6240011 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,7,97,919]}])

private lemma pr01p6862087 : Nat.Prime 6862087 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,7,11,4951]},
    .lucas {root := 6, primeFactors := [2,3,5,11]}])

private lemma pr01p7475641 : Nat.Prime 7475641 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,62297]},
    .lucas {root := 3, primeFactors := [2,13,599]}])

private lemma pr01p20761980649 : Nat.Prime 20761980649 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,137,149,42379]},
    .lucas {root := 2, primeFactors := [2,3,7,1009]}])

private lemma pr01p20762263559 : Nat.Prime 20762263559 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,10381131779]},
    .lucas {root := 2, primeFactors := [2,5190565889]},
    .lucas {root := 3, primeFactors := [2,41,7727]},
    .lucas {root := 5, primeFactors := [2,3863]},
    .lucas {root := 5, primeFactors := [2,1931]},
    .lucas {root := 2, primeFactors := [2,5,193]}])

private lemma pr01p20768160529 : Nat.Prime 20768160529 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,61,2364317]},
    .lucas {root := 2, primeFactors := [2,591079]},
    .lucas {root := 3, primeFactors := [2,3,29,43,79]}])

private lemma pr01p27735549451 : Nat.Prime 27735549451 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,7,26414809]},
    .lucas {root := 17, primeFactors := [2,3,7,157231]},
    .lucas {root := 3, primeFactors := [2,3,5,1747]},
    .lucas {root := 2, primeFactors := [2,3,97]}])

private lemma pr01p27735832361 : Nat.Prime 27735832361 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,693395809]},
    .lucas {root := 11, primeFactors := [2,3,7,433,2383]},
    .lucas {root := 5, primeFactors := [2,3,397]}])

private lemma pr01p27739612391 : Nat.Prime 27739612391 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,5,7,8783,45119]},
    .lucas {root := 5, primeFactors := [2,4391]},
    .lucas {root := 14, primeFactors := [2,5,439]},
    .lucas {root := 7, primeFactors := [2,17,1327]},
    .lucas {root := 3, primeFactors := [2,3,13,17]}])

private lemma pr01p48275249507 : Nat.Prime 48275249507 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,2194329523]},
    .lucas {root := 3, primeFactors := [2,3,7,11,4749631]},
    .lucas {root := 3, primeFactors := [2,3,5,17,67,139]}])

private lemma pr01p48277366447 : Nat.Prime 48277366447 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,29,821,337949]},
    .lucas {root := 2, primeFactors := [2,13,67,97]}])

private lemma pr01p48281146477 : Nat.Prime 48281146477 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,107,37602139]},
    .lucas {root := 2, primeFactors := [2,3,7,37,24197]},
    .lucas {root := 2, primeFactors := [2,23,263]}])

private lemma pr01p48281429387 : Nat.Prime 48281429387 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,23,79,13286029]},
    .lucas {root := 14, primeFactors := [2,3,7,277,571]}])

private lemma pr01p55248818309 : Nat.Prime 55248818309 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13812204577]},
    .lucas {root := 5, primeFactors := [2,3,143877131]},
    .lucas {root := 2, primeFactors := [2,5,14387713]},
    .lucas {root := 10, primeFactors := [2,3,17,19,29]}])

private lemma pr01p55250935249 : Nat.Prime 55250935249 := by
  primality (cert := .witnesses [.lucas {root := 14, primeFactors := [2,3,23,251,8669]},
    .lucas {root := 2, primeFactors := [2,11,197]}])

private lemma pr01p55254715279 : Nat.Prime 55254715279 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,7,293,4490063]},
    .lucas {root := 5, primeFactors := [2,2245031]},
    .lucas {root := 17, primeFactors := [2,5,23,43,227]}])

private lemma pr01p55254998189 : Nat.Prime 55254998189 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13,6287551]},
    .lucas {root := 3, primeFactors := [2,3,5,167,251]}])

private lemma pr01p62222387111 : Nat.Prime 62222387111 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,5,13,478633747]},
    .lucas {root := 2, primeFactors := [2,3,79772291]},
    .lucas {root := 6, primeFactors := [2,5,13,613633]},
    .lucas {root := 14, primeFactors := [2,3,17,47]}])

private lemma pr01p62224504051 : Nat.Prime 62224504051 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,79,199,26387]},
    .lucas {root := 2, primeFactors := [2,79,167]}])

private lemma pr01p62228284081 : Nat.Prime 62228284081 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,5,259284517]},
    .lucas {root := 2, primeFactors := [2,3,151,143093]},
    .lucas {root := 2, primeFactors := [2,83,431]}])

private lemma pr01p62228566991 : Nat.Prime 62228566991 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,5,71,87645869]},
    .lucas {root := 2, primeFactors := [2,43,509569]},
    .lucas {root := 13, primeFactors := [2,3,1327]},
    .lucas {root := 3, primeFactors := [2,3,13,17]}])

lemma mem7171869 : 7171869 ∈ A := by
  refine prColumn 7171869 0 0 5849 (by decide) ?_ ?_ ?_
  · exact prZero (by decide) pr01p62228566991 pr01p20761980649
  · exact prZero (by decide) pr01p55254998189 pr01p27735549451
  · exact prTwo (by decide) (by decide) pr01p48281429387 pr01p5849 pr01p5934197

lemma mem7313324 : 7313324 ∈ A := by
  refine prColumn 7313324 0 0 4643 (by decide) ?_ ?_ ?_
  · exact prZero (by decide) pr01p62228284081 pr01p20762263559
  · exact prZero (by decide) pr01p55254715279 pr01p27735832361
  · exact prTwo (by decide) (by decide) pr01p48281146477 pr01p4643 pr01p7475641

lemma mem9203339 : 9203339 ∈ A := by
  refine prColumn 9203339 7529 0 5563 (by decide) ?_ ?_ ?_
  · exact prTwo (by decide) (by decide) pr01p62224504051 pr01p7529 pr01p2758141
  · exact prZero (by decide) pr01p55250935249 pr01p27739612391
  · exact prTwo (by decide) (by decide) pr01p48277366447 pr01p5563 pr01p6240011

lemma mem10261809 : 10261809 ∈ A := by
  refine prColumn 10261809 0 34319 5059 (by decide) ?_ ?_ ?_
  · exact prZero (by decide) pr01p62222387111 pr01p20768160529
  · exact prTwo (by decide) (by decide) pr01p55248818309 pr01p34319 pr01p808349
  · exact prTwo (by decide) (by decide) pr01p48275249507 pr01p5059 pr01p6862087

end JDN
end
