import Conjectures.TriangleLogSaving.Dn06.ColumnSpec

open Finset DN03
open scoped Classical
noncomputable section
namespace JDN


private lemma pr13p4391 : Nat.Prime 4391 := by
  primality (cert := .witnesses [.lucas {root := 14, primeFactors := [2,5,439]}])

private lemma pr13p4679 : Nat.Prime 4679 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,2339]},
    .lucas {root := 2, primeFactors := [2,7,167]}])

private lemma pr13p5381 : Nat.Prime 5381 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,269]}])

private lemma pr13p5693 : Nat.Prime 5693 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,1423]},
    .lucas {root := 3, primeFactors := [2,3,79]}])

private lemma pr13p40507 : Nat.Prime 40507 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,43,157]}])

private lemma pr13p60139 : Nat.Prime 60139 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,13,257]}])

private lemma pr13p73597 : Nat.Prime 73597 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,6133]},
    .lucas {root := 5, primeFactors := [2,3,7,73]}])

private lemma pr13p80627 : Nat.Prime 80627 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,13,443]}])

private lemma pr13p333071 : Nat.Prime 333071 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,5,19,1753]},
    .lucas {root := 7, primeFactors := [2,3,73]}])

private lemma pr13p459467 : Nat.Prime 459467 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,37,887]}])

private lemma pr13p561599 : Nat.Prime 561599 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,227,1237]},
    .lucas {root := 2, primeFactors := [2,3,103]}])

private lemma pr13p835117 : Nat.Prime 835117 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,69593]},
    .lucas {root := 3, primeFactors := [2,8699]},
    .lucas {root := 2, primeFactors := [2,4349]},
    .lucas {root := 2, primeFactors := [2,1087]},
    .lucas {root := 3, primeFactors := [2,3,181]}])

private lemma pr13p7164757 : Nat.Prime 7164757 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,199021]},
    .lucas {root := 10, primeFactors := [2,3,5,31,107]}])

private lemma pr13p7228321 : Nat.Prime 7228321 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,3,5,11,37]}])

private lemma pr13p7582541 : Nat.Prime 7582541 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,7,41,1321]},
    .lucas {root := 13, primeFactors := [2,3,5,11]}])

private lemma pr13p9279793 : Nat.Prime 9279793 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,21481]},
    .lucas {root := 13, primeFactors := [2,3,5,179]}])

private lemma pr13p26800433459 : Nat.Prime 26800433459 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,10513,1274633]},
    .lucas {root := 7, primeFactors := [2,3,73]},
    .lucas {root := 3, primeFactors := [2,283,563]}])

private lemma pr13p26841823997 : Nat.Prime 26841823997 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13,79,173,179,211]}])

private lemma pr13p26847745157 : Nat.Prime 26847745157 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,6711936289]},
    .lucas {root := 13, primeFactors := [2,3,59,1185017]},
    .lucas {root := 3, primeFactors := [2,7,3023]},
    .lucas {root := 5, primeFactors := [2,1511]},
    .lucas {root := 11, primeFactors := [2,5,151]}])

private lemma pr13p40794882761 : Nat.Prime 40794882761 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,5,31,439,74941]},
    .lucas {root := 6, primeFactors := [2,3,5,1249]},
    .lucas {root := 7, primeFactors := [2,3,13]}])

private lemma pr13p42188894519 : Nat.Prime 42188894519 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,21094447259]},
    .lucas {root := 2, primeFactors := [2,10547223629]},
    .lucas {root := 2, primeFactors := [2,2636805907]},
    .lucas {root := 2, primeFactors := [2,3,7,479,14563]},
    .lucas {root := 3, primeFactors := [2,3,809]}])

private lemma pr13p42195664879 : Nat.Prime 42195664879 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,17,41,10089829]},
    .lucas {root := 6, primeFactors := [2,3,7,40039]},
    .lucas {root := 6, primeFactors := [2,3,6673]},
    .lucas {root := 5, primeFactors := [2,3,139]}])

private lemma pr13p42201586039 : Nat.Prime 42201586039 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,137,51340129]},
    .lucas {root := 17, primeFactors := [2,3,7,19,4021]},
    .lucas {root := 2, primeFactors := [2,3,5,67]}])

private lemma pr13p42242976577 : Nat.Prime 42242976577 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,73,541,619]}])

private lemma pr13p49162463321 : Nat.Prime 49162463321 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,4229,290627]},
    .lucas {root := 2, primeFactors := [2,7,151]},
    .lucas {root := 2, primeFactors := [2,7,20759]},
    .lucas {root := 7, primeFactors := [2,97,107]}])

private lemma pr13p49169233681 : Nat.Prime 49169233681 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,5,7,29267401]},
    .lucas {root := 26, primeFactors := [2,3,5,48779]},
    .lucas {root := 2, primeFactors := [2,29]}])

private lemma pr13p49175154841 : Nat.Prime 49175154841 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,5,7,58541851]},
    .lucas {root := 3, primeFactors := [2,3,5,19,41,167]}])

private lemma pr13p49216545379 : Nat.Prime 49216545379 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,11,13,70039]},
    .lucas {root := 3, primeFactors := [2,3,1297]},
    .lucas {root := 10, primeFactors := [2,3]}])

private lemma pr13p56136032123 : Nat.Prime 56136032123 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,179,156804559]},
    .lucas {root := 7, primeFactors := [2,3,3697,7069]},
    .lucas {root := 5, primeFactors := [2,3,7,11]},
    .lucas {root := 2, primeFactors := [2,3,19,31]}])

private lemma pr13p56142802483 : Nat.Prime 56142802483 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,13,167,4310057]},
    .lucas {root := 3, primeFactors := [2,37,14561]},
    .lucas {root := 6, primeFactors := [2,5,7,13]}])

private lemma pr13p56148723643 : Nat.Prime 56148723643 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,11,23,36988619]},
    .lucas {root := 2, primeFactors := [2,83,222823]},
    .lucas {root := 3, primeFactors := [2,3,12379]},
    .lucas {root := 2, primeFactors := [2,3,2063]},
    .lucas {root := 5, primeFactors := [2,1031]},
    .lucas {root := 14, primeFactors := [2,5,103]}])

private lemma pr13p56190114181 : Nat.Prime 56190114181 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,104055767]},
    .lucas {root := 5, primeFactors := [2,37,1406159]},
    .lucas {root := 19, primeFactors := [2,13,54083]},
    .lucas {root := 2, primeFactors := [2,7,3863]},
    .lucas {root := 5, primeFactors := [2,1931]},
    .lucas {root := 2, primeFactors := [2,5,193]}])

lemma mem3026398274 : 3026398274 ∈ A := by
  refine prColumn 3026398274 0 60139 4391 (by decide) ?_ ?_ ?_
  · exact prZero (by decide) pr13p56190114181 pr13p26800433459
  · exact prTwo (by decide) (by decide) pr13p49216545379 pr13p60139 pr13p561599
  · exact prTwo (by decide) (by decide) pr13p42242976577 pr13p4391 pr13p9279793

lemma mem3047093543 : 3047093543 ∈ A := by
  refine prColumn 3047093543 0 73597 5693 (by decide) ?_ ?_ ?_
  · exact prZero (by decide) pr13p56148723643 pr13p26841823997
  · exact prTwo (by decide) (by decide) pr13p49175154841 pr13p73597 pr13p459467
  · exact prTwo (by decide) (by decide) pr13p42201586039 pr13p5693 pr13p7164757

lemma mem3050054123 : 3050054123 ∈ A := by
  refine prColumn 3050054123 0 4679 0 (by decide) ?_ ?_ ?_
  · exact prZero (by decide) pr13p56142802483 pr13p26847745157
  · exact prTwo (by decide) (by decide) pr13p49169233681 pr13p4679 pr13p7228321
  · exact prZero (by decide) pr13p42195664879 pr13p40794882761

lemma mem3053439303 : 3053439303 ∈ A := by
  refine prColumn 3053439303 80627 40507 5381 (by decide) ?_ ?_ ?_
  · exact prTwo (by decide) (by decide) pr13p56136032123 pr13p80627 pr13p333071
  · exact prTwo (by decide) (by decide) pr13p49162463321 pr13p40507 pr13p835117
  · exact prTwo (by decide) (by decide) pr13p42188894519 pr13p5381 pr13p7582541

end JDN
end
