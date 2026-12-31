import Conjectures.TriangleLogSaving.Dn06.ColumnSpec

open Finset DN03
open scoped Classical
noncomputable section
namespace JDN


private lemma pr06p4363 : Nat.Prime 4363 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,727]}])

private lemma pr06p4391 : Nat.Prime 4391 := by
  primality (cert := .witnesses [.lucas {root := 14, primeFactors := [2,5,439]}])

private lemma pr06p7019 : Nat.Prime 7019 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,29]}])

private lemma pr06p8233 : Nat.Prime 8233 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,7]}])

private lemma pr06p135197 : Nat.Prime 135197 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,73,463]}])

private lemma pr06p259219 : Nat.Prime 259219 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,14401]},
    .lucas {root := 11, primeFactors := [2,3,5]}])

private lemma pr06p3999439 : Nat.Prime 3999439 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,83,2677]},
    .lucas {root := 2, primeFactors := [2,3,223]}])

private lemma pr06p4252841 : Nat.Prime 4252841 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,5,106321]},
    .lucas {root := 13, primeFactors := [2,3,5,443]}])

private lemma pr06p4814363 : Nat.Prime 4814363 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,31,11093]},
    .lucas {root := 2, primeFactors := [2,47,59]}])

private lemma pr06p7993963 : Nat.Prime 7993963 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,444109]},
    .lucas {root := 10, primeFactors := [2,3,7,17,311]}])

private lemma pr06p21066502349 : Nat.Prime 21066502349 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5266625587]},
    .lucas {root := 2, primeFactors := [2,3,8867,98993]},
    .lucas {root := 2, primeFactors := [2,11,13,31]},
    .lucas {root := 3, primeFactors := [2,23,269]}])

private lemma pr06p21098493539 : Nat.Prime 21098493539 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,23,458662903]},
    .lucas {root := 5, primeFactors := [2,3,4759,16063]},
    .lucas {root := 3, primeFactors := [2,3,13,61]},
    .lucas {root := 5, primeFactors := [2,3,2677]},
    .lucas {root := 2, primeFactors := [2,3,223]}])

private lemma pr06p21154353929 : Nat.Prime 21154353929 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,79,33472079]},
    .lucas {root := 7, primeFactors := [2,16736039]},
    .lucas {root := 11, primeFactors := [2,11,760729]},
    .lucas {root := 11, primeFactors := [2,3,29,1093]},
    .lucas {root := 5, primeFactors := [2,3,7,13]}])

private lemma pr06p27978634571 : Nat.Prime 27978634571 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,137,3331,6131]},
    .lucas {root := 3, primeFactors := [2,3,5,37]},
    .lucas {root := 2, primeFactors := [2,5,613]}])

private lemma pr06p28040071151 : Nat.Prime 28040071151 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,5,7,13,17,51787]},
    .lucas {root := 3, primeFactors := [2,3,7,137]}])

private lemma pr06p28127922731 : Nat.Prime 28127922731 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,17,29,73,78157]},
    .lucas {root := 6, primeFactors := [2,3,13,167]}])

private lemma pr06p34952203373 : Nat.Prime 34952203373 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,83,105277721]},
    .lucas {root := 6, primeFactors := [2,5,839,3137]},
    .lucas {root := 3, primeFactors := [2,7]}])

private lemma pr06p47889056107 : Nat.Prime 47889056107 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,433,6144349]},
    .lucas {root := 2, primeFactors := [2,3,7,193,379]}])

private lemma pr06p47944916497 : Nat.Prime 47944916497 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,163,680881]},
    .lucas {root := 7, primeFactors := [2,3,5,2837]},
    .lucas {root := 2, primeFactors := [2,709]}])

private lemma pr06p47976907687 : Nat.Prime 47976907687 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,31147,256723]},
    .lucas {root := 2, primeFactors := [2,3,29,179]},
    .lucas {root := 2, primeFactors := [2,3,42787]},
    .lucas {root := 5, primeFactors := [2,3,2377]},
    .lucas {root := 5, primeFactors := [2,3,11]}])

private lemma pr06p48038344267 : Nat.Prime 48038344267 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,11,3517,206953]},
    .lucas {root := 2, primeFactors := [2,3,293]},
    .lucas {root := 5, primeFactors := [2,3,8623]},
    .lucas {root := 3, primeFactors := [2,3,479]}])

private lemma pr06p54862624909 : Nat.Prime 54862624909 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,13,29,19913]},
    .lucas {root := 3, primeFactors := [2,19,131]}])

private lemma pr06p54918485299 : Nat.Prime 54918485299 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,14143,71909]},
    .lucas {root := 3, primeFactors := [2,3,2357]},
    .lucas {root := 2, primeFactors := [2,19,31]},
    .lucas {root := 2, primeFactors := [2,17977]},
    .lucas {root := 5, primeFactors := [2,3,7,107]}])

private lemma pr06p54950476489 : Nat.Prime 54950476489 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,1153,1985779]},
    .lucas {root := 5, primeFactors := [2,3]},
    .lucas {root := 3, primeFactors := [2,3,110321]},
    .lucas {root := 6, primeFactors := [2,5,7,197]}])

private lemma pr06p55011913069 : Nat.Prime 55011913069 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,7,1367,479081]},
    .lucas {root := 5, primeFactors := [2,683]},
    .lucas {root := 3, primeFactors := [2,5,7,29,59]}])

private lemma pr06p61836193711 : Nat.Prime 61836193711 := by
  primality (cert := .witnesses [.lucas {root := 12, primeFactors := [2,3,5,20249,33931]},
    .lucas {root := 3, primeFactors := [2,2531]},
    .lucas {root := 2, primeFactors := [2,5,11,23]},
    .lucas {root := 2, primeFactors := [2,3,5,13,29]}])

private lemma pr06p61892054101 : Nat.Prime 61892054101 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,2741,8363]},
    .lucas {root := 2, primeFactors := [2,5,137]},
    .lucas {root := 2, primeFactors := [2,37,113]}])

private lemma pr06p61924045291 : Nat.Prime 61924045291 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,5,1973,1046191]},
    .lucas {root := 2, primeFactors := [2,17,29]},
    .lucas {root := 6, primeFactors := [2,3,5,43,811]}])

private lemma pr06p61985481871 : Nat.Prime 61985481871 := by
  primality (cert := .witnesses [.lucas {root := 29, primeFactors := [2,3,5,13,73,761,2861]},
    .lucas {root := 2, primeFactors := [2,5,11,13]}])

lemma mem128714429 : 128714429 ∈ A := by
  refine prColumn 128714429 4363 0 0 (by decide) ?_ ?_ ?_
  · exact prTwo (by decide) (by decide) pr06p61985481871 pr06p4363 pr06p4814363
  · exact prZero (by decide) pr06p55011913069 pr06p27978634571
  · exact prZero (by decide) pr06p48038344267 pr06p34952203373

lemma mem159432719 : 159432719 ∈ A := by
  refine prColumn 159432719 0 0 8233 (by decide) ?_ ?_ ?_
  · exact prZero (by decide) pr06p61924045291 pr06p21066502349
  · exact prZero (by decide) pr06p54950476489 pr06p28040071151
  · exact prTwo (by decide) (by decide) pr06p47976907687 pr06p8233 pr06p4252841

lemma mem175428314 : 175428314 ∈ A := by
  refine prColumn 175428314 0 7019 135197 (by decide) ?_ ?_ ?_
  · exact prZero (by decide) pr06p61892054101 pr06p21098493539
  · exact prTwo (by decide) (by decide) pr06p54918485299 pr06p7019 pr06p3999439
  · exact prTwo (by decide) (by decide) pr06p47944916497 pr06p135197 pr06p259219

lemma mem203358509 : 203358509 ∈ A := by
  refine prColumn 203358509 0 0 4391 (by decide) ?_ ?_ ?_
  · exact prZero (by decide) pr06p61836193711 pr06p21154353929
  · exact prZero (by decide) pr06p54862624909 pr06p28127922731
  · exact prTwo (by decide) (by decide) pr06p47889056107 pr06p4391 pr06p7993963

end JDN
end
