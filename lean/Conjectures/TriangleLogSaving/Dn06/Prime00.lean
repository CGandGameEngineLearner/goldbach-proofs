import Conjectures.TriangleLogSaving.Dn06.ColumnSpec

open Finset DN03
open scoped Classical
noncomputable section
namespace JDN


private lemma pr00p4493 : Nat.Prime 4493 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,1123]},
    .lucas {root := 2, primeFactors := [2,3,11,17]}])

private lemma pr00p5009 : Nat.Prime 5009 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,313]}])

private lemma pr00p5689 : Nat.Prime 5689 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,79]}])

private lemma pr00p7283 : Nat.Prime 7283 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,331]}])

private lemma pr00p8887 : Nat.Prime 8887 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,1481]},
    .lucas {root := 3, primeFactors := [2,5,37]}])

private lemma pr00p89527 : Nat.Prime 89527 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,43,347]}])

private lemma pr00p309713 : Nat.Prime 309713 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,13,1489]},
    .lucas {root := 14, primeFactors := [2,3,31]}])

private lemma pr00p2336177 : Nat.Prime 2336177 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,146011]},
    .lucas {root := 2, primeFactors := [2,3,5,31,157]}])

private lemma pr00p4764691 : Nat.Prime 4764691 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,7,2521]},
    .lucas {root := 17, primeFactors := [2,3,5,7]}])

private lemma pr00p6101027 : Nat.Prime 6101027 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,23,132631]},
    .lucas {root := 3, primeFactors := [2,3,5,4421]},
    .lucas {root := 3, primeFactors := [2,5,13,17]}])

private lemma pr00p6170317 : Nat.Prime 6170317 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,167,3079]},
    .lucas {root := 6, primeFactors := [2,3,19]}])

private lemma pr00p6928487 : Nat.Prime 6928487 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,17,11987]},
    .lucas {root := 2, primeFactors := [2,13,461]}])

private lemma pr00p20749665479 : Nat.Prime 20749665479 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,9859,1052321]},
    .lucas {root := 2, primeFactors := [2,3,31,53]},
    .lucas {root := 3, primeFactors := [2,5,6577]},
    .lucas {root := 5, primeFactors := [2,3,137]}])

private lemma pr00p20754106949 : Nat.Prime 20754106949 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,23,157,1436867]},
    .lucas {root := 2, primeFactors := [2,718433]},
    .lucas {root := 3, primeFactors := [2,11,13,157]}])

private lemma pr00p20757653779 : Nat.Prime 20757653779 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,23,150417781]},
    .lucas {root := 2, primeFactors := [2,3,5,29,137,631]}])

private lemma pr00p27731222581 : Nat.Prime 27731222581 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,239,1933837]},
    .lucas {root := 2, primeFactors := [2,3,29,5557]},
    .lucas {root := 2, primeFactors := [2,3,463]}])

private lemma pr00p27735173801 : Nat.Prime 27735173801 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,4793,28933]},
    .lucas {root := 3, primeFactors := [2,599]},
    .lucas {root := 2, primeFactors := [2,3,2411]},
    .lucas {root := 6, primeFactors := [2,5,241]}])

private lemma pr00p34696803083 : Nat.Prime 34696803083 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,6737,2575093]},
    .lucas {root := 3, primeFactors := [2,421]},
    .lucas {root := 2, primeFactors := [2,3,13,17,971]}])

private lemma pr00p48281805037 : Nat.Prime 48281805037 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,17417,77003]},
    .lucas {root := 3, primeFactors := [2,7,311]},
    .lucas {root := 2, primeFactors := [2,38501]},
    .lucas {root := 2, primeFactors := [2,5,7,11]}])

private lemma pr00p48285756257 : Nat.Prime 48285756257 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,1508929883]},
    .lucas {root := 2, primeFactors := [2,754464941]},
    .lucas {root := 2, primeFactors := [2,5,37723247]},
    .lucas {root := 5, primeFactors := [2,11,19,90247]},
    .lucas {root := 5, primeFactors := [2,3,13,89]}])

private lemma pr00p48289303087 : Nat.Prime 48289303087 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,107,75216983]},
    .lucas {root := 5, primeFactors := [2,37608491]},
    .lucas {root := 6, primeFactors := [2,5,1823,2063]},
    .lucas {root := 5, primeFactors := [2,911]},
    .lucas {root := 5, primeFactors := [2,1031]},
    .lucas {root := 14, primeFactors := [2,5,103]}])

private lemma pr00p48293744557 : Nat.Prime 48293744557 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,4024478713]},
    .lucas {root := 5, primeFactors := [2,3,29,5782297]},
    .lucas {root := 5, primeFactors := [2,3,13,43,431]}])

private lemma pr00p55255373839 : Nat.Prime 55255373839 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,7,1601,273913]},
    .lucas {root := 3, primeFactors := [2,5]},
    .lucas {root := 5, primeFactors := [2,3,101,113]}])

private lemma pr00p55259325059 : Nat.Prime 55259325059 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,191,1993,10369]},
    .lucas {root := 5, primeFactors := [2,3,83]},
    .lucas {root := 13, primeFactors := [2,3]}])

private lemma pr00p55262871889 : Nat.Prime 55262871889 := by
  primality (cert := .witnesses [.lucas {root := 31, primeFactors := [2,3,7,29,53,15287]},
    .lucas {root := 5, primeFactors := [2,7643]},
    .lucas {root := 2, primeFactors := [2,3821]},
    .lucas {root := 3, primeFactors := [2,5,191]}])

private lemma pr00p55267313359 : Nat.Prime 55267313359 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,67,137480879]},
    .lucas {root := 7, primeFactors := [2,1553,44263]},
    .lucas {root := 3, primeFactors := [2,97]},
    .lucas {root := 3, primeFactors := [2,3,2459]},
    .lucas {root := 2, primeFactors := [2,1229]},
    .lucas {root := 2, primeFactors := [2,307]}])

private lemma pr00p62228942641 : Nat.Prime 62228942641 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,6323,13669]},
    .lucas {root := 2, primeFactors := [2,29,109]},
    .lucas {root := 6, primeFactors := [2,3,17,67]}])

private lemma pr00p62232893861 : Nat.Prime 62232893861 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,41,75893773]},
    .lucas {root := 2, primeFactors := [2,3,6324481]},
    .lucas {root := 17, primeFactors := [2,3,5,61]}])

private lemma pr00p62236440691 : Nat.Prime 62236440691 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,2074548023]},
    .lucas {root := 5, primeFactors := [2,19,54593369]},
    .lucas {root := 3, primeFactors := [2,937,7283]},
    .lucas {root := 2, primeFactors := [2,11,331]}])

private lemma pr00p62240882161 : Nat.Prime 62240882161 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,259337009]},
    .lucas {root := 6, primeFactors := [2,7,330787]},
    .lucas {root := 3, primeFactors := [2,3,17,23,47]}])

lemma mem1014284 : 1014284 ∈ A := by
  refine prColumn 1014284 0 4493 0 (by decide) ?_ ?_ ?_
  · exact prZero (by decide) pr00p62240882161 pr00p20749665479
  · exact prTwo (by decide) (by decide) pr00p55267313359 pr00p4493 pr00p6170317
  · exact prZero (by decide) pr00p48293744557 pr00p34696803083

lemma mem3235019 : 3235019 ∈ A := by
  refine prColumn 3235019 0 89527 7283 (by decide) ?_ ?_ ?_
  · exact prZero (by decide) pr00p62236440691 pr00p20754106949
  · exact prTwo (by decide) (by decide) pr00p55262871889 pr00p89527 pr00p309713
  · exact prTwo (by decide) (by decide) pr00p48289303087 pr00p7283 pr00p4764691

lemma mem5008434 : 5008434 ∈ A := by
  refine prColumn 5008434 0 0 5009 (by decide) ?_ ?_ ?_
  · exact prZero (by decide) pr00p62232893861 pr00p20757653779
  · exact prZero (by decide) pr00p55259325059 pr00p27731222581
  · exact prTwo (by decide) (by decide) pr00p48285756257 pr00p5009 pr00p6928487

lemma mem6984044 : 6984044 ∈ A := by
  refine prColumn 6984044 8887 0 5689 (by decide) ?_ ?_ ?_
  · exact prTwo (by decide) (by decide) pr00p62228942641 pr00p8887 pr00p2336177
  · exact prZero (by decide) pr00p55255373839 pr00p27735173801
  · exact prTwo (by decide) (by decide) pr00p48281805037 pr00p5689 pr00p6101027

end JDN
end
