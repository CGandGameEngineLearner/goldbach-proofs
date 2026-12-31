import Conjectures.TriangleLogSaving.Dn06.ColumnSpec

open Finset DN03
open scoped Classical
noncomputable section
namespace JDN


private lemma pr08p4363 : Nat.Prime 4363 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,727]}])

private lemma pr08p4451 : Nat.Prime 4451 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,89]}])

private lemma pr08p4999 : Nat.Prime 4999 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,17]}])

private lemma pr08p9403 : Nat.Prime 9403 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,1567]},
    .lucas {root := 3, primeFactors := [2,3,29]}])

private lemma pr08p14447 : Nat.Prime 14447 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,31,233]}])

private lemma pr08p51797 : Nat.Prime 51797 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,23,563]}])

private lemma pr08p52733 : Nat.Prime 52733 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13183]},
    .lucas {root := 3, primeFactors := [2,3,13]}])

private lemma pr08p87293 : Nat.Prime 87293 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,139,157]}])

private lemma pr08p421163 : Nat.Prime 421163 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,67,449]}])

private lemma pr08p421381 : Nat.Prime 421381 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,2341]},
    .lucas {root := 7, primeFactors := [2,3,5,13]}])

private lemma pr08p698039 : Nat.Prime 698039 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,11,31729]},
    .lucas {root := 7, primeFactors := [2,3,661]}])

private lemma pr08p1580707 : Nat.Prime 1580707 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,137,641]}])

private lemma pr08p2349803 : Nat.Prime 2349803 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,13,12911]},
    .lucas {root := 23, primeFactors := [2,5,1291]},
    .lucas {root := 2, primeFactors := [2,3,5,43]}])

private lemma pr08p5837719 : Nat.Prime 5837719 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,457,2129]},
    .lucas {root := 3, primeFactors := [2,7,19]}])

private lemma pr08p6669197 : Nat.Prime 6669197 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,643,2593]},
    .lucas {root := 7, primeFactors := [2,3]}])

private lemma pr08p6697381 : Nat.Prime 6697381 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,111623]},
    .lucas {root := 5, primeFactors := [2,7,17,67]}])

private lemma pr08p22124137709 : Nat.Prime 22124137709 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,83,66638969]},
    .lucas {root := 3, primeFactors := [2,11,593,1277]},
    .lucas {root := 2, primeFactors := [2,11,29]}])

private lemma pr08p29068766411 : Nat.Prime 29068766411 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,193,15061537]},
    .lucas {root := 10, primeFactors := [2,3,7,31,241]}])

private lemma pr08p36042335213 : Nat.Prime 36042335213 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13,47,179,82387]},
    .lucas {root := 2, primeFactors := [2,3,23,199]}])

private lemma pr08p36071275313 : Nat.Prime 36071275313 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,2254454707]},
    .lucas {root := 2, primeFactors := [2,3,7,53677493]},
    .lucas {root := 2, primeFactors := [2,11,23,29,31,59]}])

private lemma pr08p46206936007 : Nat.Prime 46206936007 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,7,11,47,303997]},
    .lucas {root := 6, primeFactors := [2,3,7,11,47]}])

private lemma pr08p46834221557 : Nat.Prime 46834221557 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11708555389]},
    .lucas {root := 6, primeFactors := [2,3,3917,249097]},
    .lucas {root := 2, primeFactors := [2,11,89]},
    .lucas {root := 5, primeFactors := [2,3,97,107]}])

private lemma pr08p46919272327 : Nat.Prime 46919272327 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,23,6427,52901]},
    .lucas {root := 3, primeFactors := [2,3,7,17]},
    .lucas {root := 3, primeFactors := [2,5,23]}])

private lemma pr08p46948212427 : Nat.Prime 46948212427 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,59,149,601,1481]},
    .lucas {root := 3, primeFactors := [2,5,37]}])

private lemma pr08p53180504809 : Nat.Prime 53180504809 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,9629,230123]},
    .lucas {root := 2, primeFactors := [2,29,83]},
    .lucas {root := 2, primeFactors := [2,115061]},
    .lucas {root := 3, primeFactors := [2,5,11,523]}])

private lemma pr08p53807790359 : Nat.Prime 53807790359 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,7,23,5323,31393]},
    .lucas {root := 5, primeFactors := [2,3,887]},
    .lucas {root := 5, primeFactors := [2,3,109]}])

private lemma pr08p53892841129 : Nat.Prime 53892841129 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,7,29,157,70457]},
    .lucas {root := 3, primeFactors := [2,8807]},
    .lucas {root := 5, primeFactors := [2,7,17,37]}])

private lemma pr08p53921781229 : Nat.Prime 53921781229 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,17,137,275623]},
    .lucas {root := 3, primeFactors := [2,3,71,647]}])

private lemma pr08p60154073611 : Nat.Prime 60154073611 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,39133,51239]},
    .lucas {root := 5, primeFactors := [2,3,1087]},
    .lucas {root := 3, primeFactors := [2,3,181]},
    .lucas {root := 23, primeFactors := [2,11,17,137]}])

private lemma pr08p60781359161 : Nat.Prime 60781359161 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,1519533979]},
    .lucas {root := 2, primeFactors := [2,3,409,619207]},
    .lucas {root := 7, primeFactors := [2,3,7,23,641]}])

private lemma pr08p60866409931 : Nat.Prime 60866409931 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,28081,72251]},
    .lucas {root := 19, primeFactors := [2,3,5,13]},
    .lucas {root := 7, primeFactors := [2,5,17]}])

private lemma pr08p60895350031 : Nat.Prime 60895350031 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,31,65478871]},
    .lucas {root := 15, primeFactors := [2,3,5,631,1153]},
    .lucas {root := 5, primeFactors := [2,3]}])

lemma mem673780349 : 673780349 ∈ A := by
  refine prColumn 673780349 9403 0 0 (by decide) ?_ ?_ ?_
  · exact prTwo (by decide) (by decide) pr08p60895350031 pr08p9403 pr08p2349803
  · exact prZero (by decide) pr08p53921781229 pr08p29068766411
  · exact prZero (by decide) pr08p46948212427 pr08p36042335213

lemma mem688250399 : 688250399 ∈ A := by
  refine prColumn 688250399 0 4363 0 (by decide) ?_ ?_ ?_
  · exact prZero (by decide) pr08p60866409931 pr08p22124137709
  · exact prTwo (by decide) (by decide) pr08p53892841129 pr08p4363 pr08p6669197
  · exact prZero (by decide) pr08p46919272327 pr08p36071275313

lemma mem730775784 : 730775784 ∈ A := by
  refine prColumn 730775784 52733 4999 51797 (by decide) ?_ ?_ ?_
  · exact prTwo (by decide) (by decide) pr08p60781359161 pr08p52733 pr08p421163
  · exact prTwo (by decide) (by decide) pr08p53807790359 pr08p4999 pr08p5837719
  · exact prTwo (by decide) (by decide) pr08p46834221557 pr08p51797 pr08p698039

lemma mem1044418559 : 1044418559 ∈ A := by
  refine prColumn 1044418559 14447 4451 87293 (by decide) ?_ ?_ ?_
  · exact prTwo (by decide) (by decide) pr08p60154073611 pr08p14447 pr08p1580707
  · exact prTwo (by decide) (by decide) pr08p53180504809 pr08p4451 pr08p6697381
  · exact prTwo (by decide) (by decide) pr08p46206936007 pr08p87293 pr08p421381

end JDN
end
