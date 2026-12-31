import Conjectures.TriangleLogSaving.Dn06.ColumnSpec

open Finset DN03
open scoped Classical
noncomputable section
namespace JDN


private lemma pr11p4451 : Nat.Prime 4451 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,89]}])

private lemma pr11p4651 : Nat.Prime 4651 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,31]}])

private lemma pr11p11719 : Nat.Prime 11719 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,7,31]}])

private lemma pr11p14563 : Nat.Prime 14563 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,809]}])

private lemma pr11p51797 : Nat.Prime 51797 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,23,563]}])

private lemma pr11p649777 : Nat.Prime 649777 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,13537]},
    .lucas {root := 7, primeFactors := [2,3,47]}])

private lemma pr11p1790669 : Nat.Prime 1790669 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,11,40697]},
    .lucas {root := 3, primeFactors := [2,5087]},
    .lucas {root := 5, primeFactors := [2,2543]},
    .lucas {root := 5, primeFactors := [2,31,41]}])

private lemma pr11p3474049 : Nat.Prime 3474049 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,83,109]}])

private lemma pr11p5994817 : Nat.Prime 5994817 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,31223]},
    .lucas {root := 5, primeFactors := [2,67,233]}])

private lemma pr11p7477741 : Nat.Prime 7477741 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,41543]},
    .lucas {root := 5, primeFactors := [2,20771]},
    .lucas {root := 2, primeFactors := [2,5,31,67]}])

private lemma pr11p8605601 : Nat.Prime 8605601 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,31,347]}])

private lemma pr11p26309856389 : Nat.Prime 26309856389 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,59023,111439]},
    .lucas {root := 5, primeFactors := [2,3,1093]},
    .lucas {root := 5, primeFactors := [2,3,7,13]},
    .lucas {root := 15, primeFactors := [2,3,41,151]}])

private lemma pr11p26765242627 : Nat.Prime 26765242627 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,4460873771]},
    .lucas {root := 6, primeFactors := [2,5,19,59,383,1039]},
    .lucas {root := 3, primeFactors := [2,3,173]}])

private lemma pr11p33051081449 : Nat.Prime 33051081449 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,7,11,53654353]},
    .lucas {root := 10, primeFactors := [2,3,1117799]},
    .lucas {root := 7, primeFactors := [2,11,31,149]}])

private lemma pr11p33738811429 : Nat.Prime 33738811429 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,7,103,479,1163]},
    .lucas {root := 5, primeFactors := [2,7,83]}])

private lemma pr11p40256993993 : Nat.Prime 40256993993 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,83,113,536531]},
    .lucas {root := 2, primeFactors := [2,5,53653]},
    .lucas {root := 2, primeFactors := [2,3,17,263]}])

private lemma pr11p40630068071 : Nat.Prime 40630068071 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,5,29,41,3417163]},
    .lucas {root := 3, primeFactors := [2,3,7,59,197]}])

private lemma pr11p42278167409 : Nat.Prime 42278167409 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,17,67,2319917]},
    .lucas {root := 2, primeFactors := [2,31,53,353]}])

private lemma pr11p42360479569 : Nat.Prime 42360479569 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,11,29,83833]},
    .lucas {root := 5, primeFactors := [2,3,7,499]}])

private lemma pr11p42733553647 : Nat.Prime 42733553647 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,3853,264071]},
    .lucas {root := 2, primeFactors := [2,3,107]},
    .lucas {root := 11, primeFactors := [2,5,26407]},
    .lucas {root := 5, primeFactors := [2,3,163]}])

private lemma pr11p42965897389 : Nat.Prime 42965897389 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,43,89,935587]},
    .lucas {root := 2, primeFactors := [2,3,51977]},
    .lucas {root := 3, primeFactors := [2,73,89]}])

private lemma pr11p49251736211 : Nat.Prime 49251736211 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,59,83477519]},
    .lucas {root := 11, primeFactors := [2,193,216263]},
    .lucas {root := 5, primeFactors := [2,108131]},
    .lucas {root := 6, primeFactors := [2,5,11,983]}])

private lemma pr11p49334048371 : Nat.Prime 49334048371 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,3967,138179]},
    .lucas {root := 6, primeFactors := [2,3,661]},
    .lucas {root := 2, primeFactors := [2,59,1171]},
    .lucas {root := 2, primeFactors := [2,3,5,13]}])

private lemma pr11p49707122449 : Nat.Prime 49707122449 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,1035565051]},
    .lucas {root := 2, primeFactors := [2,3,5,13,59,9001]},
    .lucas {root := 7, primeFactors := [2,3,5]}])

private lemma pr11p49939466191 : Nat.Prime 49939466191 := by
  primality (cert := .witnesses [.lucas {root := 15, primeFactors := [2,3,5,347,4797259]},
    .lucas {root := 2, primeFactors := [2,3,799543]},
    .lucas {root := 5, primeFactors := [2,3,43,1033]},
    .lucas {root := 5, primeFactors := [2,3,43]}])

private lemma pr11p56225305013 : Nat.Prime 56225305013 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,307,2711,16889]},
    .lucas {root := 7, primeFactors := [2,5,271]},
    .lucas {root := 3, primeFactors := [2,2111]},
    .lucas {root := 7, primeFactors := [2,5,211]}])

private lemma pr11p56307617173 : Nat.Prime 56307617173 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,1564100477]},
    .lucas {root := 2, primeFactors := [2,251,1557869]},
    .lucas {root := 2, primeFactors := [2,13,29959]},
    .lucas {root := 6, primeFactors := [2,3,4993]},
    .lucas {root := 5, primeFactors := [2,3,13]}])

private lemma pr11p56680691251 : Nat.Prime 56680691251 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,1901,7951]},
    .lucas {root := 2, primeFactors := [2,5,19]},
    .lucas {root := 6, primeFactors := [2,3,5,53]}])

private lemma pr11p56913034993 : Nat.Prime 56913034993 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,11,29,1361,2731]},
    .lucas {root := 3, primeFactors := [2,5,17]},
    .lucas {root := 3, primeFactors := [2,3,5,7,13]}])

lemma mem2664937868 : 2664937868 ∈ A := by
  refine prColumn 2664937868 14563 0 4651 (by decide) ?_ ?_ ?_
  · exact prTwo (by decide) (by decide) pr11p56913034993 pr11p14563 pr11p1790669
  · exact prZero (by decide) pr11p49939466191 pr11p33051081449
  · exact prTwo (by decide) (by decide) pr11p42965897389 pr11p4651 pr11p8605601

lemma mem2781109739 : 2781109739 ∈ A := by
  refine prColumn 2781109739 0 4451 0 (by decide) ?_ ?_ ?_
  · exact prZero (by decide) pr11p56680691251 pr11p26309856389
  · exact prTwo (by decide) (by decide) pr11p49707122449 pr11p4451 pr11p7477741
  · exact prZero (by decide) pr11p42733553647 pr11p40256993993

lemma mem2967646778 : 2967646778 ∈ A := by
  refine prColumn 2967646778 4451 51797 0 (by decide) ?_ ?_ ?_
  · exact prTwo (by decide) (by decide) pr11p56307617173 pr11p4451 pr11p5994817
  · exact prTwo (by decide) (by decide) pr11p49334048371 pr11p51797 pr11p649777
  · exact prZero (by decide) pr11p42360479569 pr11p40630068071

lemma mem3008802858 : 3008802858 ∈ A := by
  refine prColumn 3008802858 0 0 11719 (by decide) ?_ ?_ ?_
  · exact prZero (by decide) pr11p56225305013 pr11p26765242627
  · exact prZero (by decide) pr11p49251736211 pr11p33738811429
  · exact prTwo (by decide) (by decide) pr11p42278167409 pr11p11719 pr11p3474049

end JDN
end
