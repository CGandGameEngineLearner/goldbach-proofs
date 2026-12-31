import Conjectures.TriangleLogSaving.Dn06.ColumnSpec

open Finset DN03
open scoped Classical
noncomputable section
namespace JDN


private lemma pr07p4363 : Nat.Prime 4363 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,727]}])

private lemma pr07p4409 : Nat.Prime 4409 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,19,29]}])

private lemma pr07p5843 : Nat.Prime 5843 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,23,127]}])

private lemma pr07p6911 : Nat.Prime 6911 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,5,691]}])

private lemma pr07p15671 : Nat.Prime 15671 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,5,1567]},
    .lucas {root := 3, primeFactors := [2,3,29]}])

private lemma pr07p27961 : Nat.Prime 27961 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,5,233]}])

private lemma pr07p42193 : Nat.Prime 42193 := by
  primality (cert := .witnesses [.lucas {root := 15, primeFactors := [2,3,293]}])

private lemma pr07p95957 : Nat.Prime 95957 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,23,149]}])

private lemma pr07p221401 : Nat.Prime 221401 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,41]}])

private lemma pr07p504953 : Nat.Prime 504953 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,71,127]}])

private lemma pr07p784409 : Nat.Prime 784409 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,71,1381]},
    .lucas {root := 2, primeFactors := [2,3,5,23]}])

private lemma pr07p1844581 : Nat.Prime 1844581 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,71,433]}])

private lemma pr07p4839817 : Nat.Prime 4839817 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,421,479]}])

private lemma pr07p5191723 : Nat.Prime 5191723 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,79,1217]},
    .lucas {root := 3, primeFactors := [2,19]}])

private lemma pr07p6467693 : Nat.Prime 6467693 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,7,11,23,83]}])

private lemma pr07p8172707 : Nat.Prime 8172707 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,53,77101]},
    .lucas {root := 7, primeFactors := [2,3,5,257]}])

private lemma pr07p22086327559 : Nat.Prime 22086327559 := by
  primality (cert := .witnesses [.lucas {root := 12, primeFactors := [2,3,29,2801,45317]},
    .lucas {root := 3, primeFactors := [2,5,7]},
    .lucas {root := 2, primeFactors := [2,11329]},
    .lucas {root := 7, primeFactors := [2,3,59]}])

private lemma pr07p29059896361 : Nat.Prime 29059896361 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,11,41,536953]},
    .lucas {root := 5, primeFactors := [2,3,13,1721]},
    .lucas {root := 3, primeFactors := [2,5,43]}])

private lemma pr07p35192113361 : Nat.Prime 35192113361 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,439901417]},
    .lucas {root := 3, primeFactors := [2,2411,22807]},
    .lucas {root := 6, primeFactors := [2,5,241]},
    .lucas {root := 3, primeFactors := [2,3,7,181]}])

private lemma pr07p35252619533 : Nat.Prime 35252619533 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13,19,35680789]},
    .lucas {root := 2, primeFactors := [2,3,11,13,29,239]}])

private lemma pr07p46957082477 : Nat.Prime 46957082477 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,31,378686149]},
    .lucas {root := 2, primeFactors := [2,3,31557179]},
    .lucas {root := 2, primeFactors := [2,15778589]},
    .lucas {root := 2, primeFactors := [2,7,19,223]}])

private lemma pr07p47110549987 : Nat.Prime 47110549987 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,23,113,1007023]},
    .lucas {root := 3, primeFactors := [2,3,47,3571]},
    .lucas {root := 2, primeFactors := [2,3,5,7,17]}])

private lemma pr07p47737928107 : Nat.Prime 47737928107 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,11,17,47,301753]},
    .lucas {root := 10, primeFactors := [2,3,11,127]}])

private lemma pr07p47798434279 : Nat.Prime 47798434279 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,13177,28789]},
    .lucas {root := 5, primeFactors := [2,3,61]},
    .lucas {root := 7, primeFactors := [2,3,2399]},
    .lucas {root := 11, primeFactors := [2,11,109]}])

private lemma pr07p53930651279 : Nat.Prime 53930651279 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,7,3852189377]},
    .lucas {root := 3, primeFactors := [2,7,631,13627]},
    .lucas {root := 2, primeFactors := [2,3,757]}])

private lemma pr07p54084118789 : Nat.Prime 54084118789 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,7,214619519]},
    .lucas {root := 7, primeFactors := [2,107309759]},
    .lucas {root := 7, primeFactors := [2,19,941,3001]},
    .lucas {root := 14, primeFactors := [2,3,5]}])

private lemma pr07p54711496909 : Nat.Prime 54711496909 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,1519763803]},
    .lucas {root := 3, primeFactors := [2,3,8101,31267]},
    .lucas {root := 6, primeFactors := [2,3,5]},
    .lucas {root := 2, primeFactors := [2,3,193]}])

private lemma pr07p54772003081 : Nat.Prime 54772003081 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,152144453]},
    .lucas {root := 2, primeFactors := [2,47,383,2113]},
    .lucas {root := 5, primeFactors := [2,3,11]}])

private lemma pr07p60904220081 : Nat.Prime 60904220081 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,11,29,101,23629]},
    .lucas {root := 2, primeFactors := [2,3,11,179]}])

private lemma pr07p61057687591 : Nat.Prime 61057687591 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,67,10125653]},
    .lucas {root := 2, primeFactors := [2,2531413]},
    .lucas {root := 2, primeFactors := [2,3,13,601]}])

private lemma pr07p61685065711 : Nat.Prime 61685065711 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,5,685389619]},
    .lucas {root := 2, primeFactors := [2,3,38077201]},
    .lucas {root := 13, primeFactors := [2,3,5,7,1511]},
    .lucas {root := 11, primeFactors := [2,5,151]}])

private lemma pr07p61745571883 : Nat.Prime 61745571883 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,71,48314219]},
    .lucas {root := 2, primeFactors := [2,24157109]},
    .lucas {root := 2, primeFactors := [2,2213,2729]},
    .lucas {root := 2, primeFactors := [2,7,79]},
    .lucas {root := 3, primeFactors := [2,11,31]}])

lemma mem248669423 : 248669423 ∈ A := by
  refine prColumn 248669423 95957 4363 0 (by decide) ?_ ?_ ?_
  · exact prTwo (by decide) (by decide) pr07p61745571883 pr07p95957 pr07p221401
  · exact prTwo (by decide) (by decide) pr07p54772003081 pr07p4363 pr07p6467693
  · exact prZero (by decide) pr07p47798434279 pr07p35192113361

lemma mem278922509 : 278922509 ∈ A := by
  refine prColumn 278922509 42193 5843 0 (by decide) ?_ ?_ ?_
  · exact prTwo (by decide) (by decide) pr07p61685065711 pr07p42193 pr07p504953
  · exact prTwo (by decide) (by decide) pr07p54711496909 pr07p5843 pr07p4839817
  · exact prZero (by decide) pr07p47737928107 pr07p35252619533

lemma mem592611569 : 592611569 ∈ A := by
  refine prColumn 592611569 27961 15671 6911 (by decide) ?_ ?_ ?_
  · exact prTwo (by decide) (by decide) pr07p61057687591 pr07p27961 pr07p784409
  · exact prTwo (by decide) (by decide) pr07p54084118789 pr07p15671 pr07p1844581
  · exact prTwo (by decide) (by decide) pr07p47110549987 pr07p6911 pr07p5191723

lemma mem669345324 : 669345324 ∈ A := by
  refine prColumn 669345324 0 0 4409 (by decide) ?_ ?_ ?_
  · exact prZero (by decide) pr07p60904220081 pr07p22086327559
  · exact prZero (by decide) pr07p53930651279 pr07p29059896361
  · exact prTwo (by decide) (by decide) pr07p46957082477 pr07p4409 pr07p8172707

end JDN
end
