import Conjectures.TriangleLogSaving.Dn06.ColumnSpec

open Finset DN03
open scoped Classical
noncomputable section
namespace JDN


private lemma pr18p4441 : Nat.Prime 4441 := by
  primality (cert := .witnesses [.lucas {root := 21, primeFactors := [2,3,5,37]}])

private lemma pr18p5099 : Nat.Prime 5099 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,2549]},
    .lucas {root := 2, primeFactors := [2,7,13]}])

private lemma pr18p6079 : Nat.Prime 6079 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,3,1013]}])

private lemma pr18p8747 : Nat.Prime 8747 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,4373]},
    .lucas {root := 2, primeFactors := [2,1093]},
    .lucas {root := 5, primeFactors := [2,3,7,13]}])

private lemma pr18p177467 : Nat.Prime 177467 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,89,997]}])

private lemma pr18p192547 : Nat.Prime 192547 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,19,563]}])

private lemma pr18p4707713 : Nat.Prime 4707713 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,36779]},
    .lucas {root := 2, primeFactors := [2,7,37,71]}])

private lemma pr18p6703111 : Nat.Prime 6703111 := by
  primality (cert := .witnesses [.lucas {root := 19, primeFactors := [2,3,5,71,1049]},
    .lucas {root := 3, primeFactors := [2,131]}])

private lemma pr18p6768269 : Nat.Prime 6768269 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13,73,1783]},
    .lucas {root := 10, primeFactors := [2,3,11]}])

private lemma pr18p9252413 : Nat.Prime 9252413 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13,13687]},
    .lucas {root := 3, primeFactors := [2,3,2281]},
    .lucas {root := 7, primeFactors := [2,3,5,19]}])

private lemma pr18p27142828529 : Nat.Prime 27142828529 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,41,41376263]},
    .lucas {root := 5, primeFactors := [2,19,47,23167]},
    .lucas {root := 3, primeFactors := [2,3,11,13]}])

private lemma pr18p27197169647 : Nat.Prime 27197169647 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,223,60980201]},
    .lucas {root := 3, primeFactors := [2,5,304901]},
    .lucas {root := 2, primeFactors := [2,5,3049]},
    .lucas {root := 11, primeFactors := [2,3,127]}])

private lemma pr18p27205594187 : Nat.Prime 27205594187 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13602797093]},
    .lucas {root := 2, primeFactors := [2,3400699273]},
    .lucas {root := 5, primeFactors := [2,3,1283,110441]},
    .lucas {root := 2, primeFactors := [2,641]},
    .lucas {root := 13, primeFactors := [2,5,11,251]}])

private lemma pr18p27231228007 : Nat.Prime 27231228007 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,89,107,476587]},
    .lucas {root := 5, primeFactors := [2,3,11,29,83]}])

private lemma pr18p34116397331 : Nat.Prime 34116397331 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,53,64370561]},
    .lucas {root := 3, primeFactors := [2,5,23,4373]},
    .lucas {root := 2, primeFactors := [2,1093]},
    .lucas {root := 5, primeFactors := [2,3,7,13]}])

private lemma pr18p34204796809 : Nat.Prime 34204796809 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,7,13,29,613,881]}])

private lemma pr18p41152731791 : Nat.Prime 41152731791 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,5,101,107,380797]},
    .lucas {root := 5, primeFactors := [2,3,13,2441]},
    .lucas {root := 6, primeFactors := [2,5,61]}])

private lemma pr18p41812182029 : Nat.Prime 41812182029 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,4567,2288821]},
    .lucas {root := 3, primeFactors := [2,3,761]},
    .lucas {root := 7, primeFactors := [2,3,5,37,1031]},
    .lucas {root := 14, primeFactors := [2,5,103]}])

private lemma pr18p41837815849 : Nat.Prime 41837815849 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,1743242327]},
    .lucas {root := 5, primeFactors := [2,7,17788187]},
    .lucas {root := 2, primeFactors := [2,13,751,911]}])

private lemma pr18p41846240389 : Nat.Prime 41846240389 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,23,151616813]},
    .lucas {root := 2, primeFactors := [2,17,2229659]},
    .lucas {root := 2, primeFactors := [2,1114829]},
    .lucas {root := 2, primeFactors := [2,11,13,1949]},
    .lucas {root := 2, primeFactors := [2,487]}])

private lemma pr18p41900581507 : Nat.Prime 41900581507 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,997632893]},
    .lucas {root := 2, primeFactors := [2,73,3416551]},
    .lucas {root := 13, primeFactors := [2,3,5,22777]},
    .lucas {root := 7, primeFactors := [2,3,13,73]}])

private lemma pr18p48785750831 : Nat.Prime 48785750831 := by
  primality (cert := .witnesses [.lucas {root := 19, primeFactors := [2,5,29,457,368111]},
    .lucas {root := 7, primeFactors := [2,5,131,281]}])

private lemma pr18p48811384651 : Nat.Prime 48811384651 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,5,7,46487033]},
    .lucas {root := 3, primeFactors := [2,631,9209]},
    .lucas {root := 3, primeFactors := [2,1151]},
    .lucas {root := 17, primeFactors := [2,5,23]}])

private lemma pr18p48819809191 : Nat.Prime 48819809191 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,103,15799291]},
    .lucas {root := 3, primeFactors := [2,3,5,13,17,2383]},
    .lucas {root := 5, primeFactors := [2,3,397]}])

private lemma pr18p48874150309 : Nat.Prime 48874150309 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,4072845859]},
    .lucas {root := 10, primeFactors := [2,3,6143,110501]},
    .lucas {root := 5, primeFactors := [2,37,83]},
    .lucas {root := 2, primeFactors := [2,5,13,17]}])

private lemma pr18p55759319633 : Nat.Prime 55759319633 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,26387,132071]},
    .lucas {root := 2, primeFactors := [2,79,167]},
    .lucas {root := 14, primeFactors := [2,5,47,281]}])

private lemma pr18p55784953453 : Nat.Prime 55784953453 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,4648746121]},
    .lucas {root := 11, primeFactors := [2,3,5,503,77017]},
    .lucas {root := 7, primeFactors := [2,3,3209]},
    .lucas {root := 3, primeFactors := [2,401]}])

private lemma pr18p55793377993 : Nat.Prime 55793377993 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,11,257,822329]},
    .lucas {root := 3, primeFactors := [2,13,7907]},
    .lucas {root := 2, primeFactors := [2,59,67]}])

private lemma pr18p55847719111 : Nat.Prime 55847719111 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,1861590637]},
    .lucas {root := 2, primeFactors := [2,3,51710851]},
    .lucas {root := 2, primeFactors := [2,3,5,114913]},
    .lucas {root := 5, primeFactors := [2,3,7,19]}])

lemma mem3197595809 : 3197595809 ∈ A := by
  refine prColumn 3197595809 0 0 4441 (by decide) ?_ ?_ ?_
  · exact prZero (by decide) pr18p55847719111 pr18p27142828529
  · exact prZero (by decide) pr18p48874150309 pr18p34116397331
  · exact prTwo (by decide) (by decide) pr18p41900581507 pr18p4441 pr18p9252413

lemma mem3224766368 : 3224766368 ∈ A := by
  refine prColumn 3224766368 0 177467 6079 (by decide) ?_ ?_ ?_
  · exact prZero (by decide) pr18p55793377993 pr18p27197169647
  · exact prTwo (by decide) (by decide) pr18p48819809191 pr18p177467 pr18p192547
  · exact prTwo (by decide) (by decide) pr18p41846240389 pr18p6079 pr18p6768269

lemma mem3228978638 : 3228978638 ∈ A := by
  refine prColumn 3228978638 0 5099 0 (by decide) ?_ ?_ ?_
  · exact prZero (by decide) pr18p55784953453 pr18p27205594187
  · exact prTwo (by decide) (by decide) pr18p48811384651 pr18p5099 pr18p6703111
  · exact prZero (by decide) pr18p41837815849 pr18p41152731791

lemma mem3241795548 : 3241795548 ∈ A := by
  refine prColumn 3241795548 0 0 8747 (by decide) ?_ ?_ ?_
  · exact prZero (by decide) pr18p55759319633 pr18p27231228007
  · exact prZero (by decide) pr18p48785750831 pr18p34204796809
  · exact prTwo (by decide) (by decide) pr18p41812182029 pr18p8747 pr18p4707713

end JDN
end
