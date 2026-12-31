import Conjectures.TriangleLogSaving.Dn06.ColumnSpec

open Finset DN03
open scoped Classical
noncomputable section
namespace JDN


private lemma pr21p4421 : Nat.Prime 4421 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,13,17]}])

private lemma pr21p4447 : Nat.Prime 4447 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,13,19]}])

private lemma pr21p8317 : Nat.Prime 8317 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,7,11]}])

private lemma pr21p16607 : Nat.Prime 16607 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,19,23]}])

private lemma pr21p28751 : Nat.Prime 28751 := by
  primality (cert := .witnesses [.lucas {root := 14, primeFactors := [2,5,23]}])

private lemma pr21p112771 : Nat.Prime 112771 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,7,179]}])

private lemma pr21p120283 : Nat.Prime 120283 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,20047]},
    .lucas {root := 3, primeFactors := [2,3,13,257]}])

private lemma pr21p227719 : Nat.Prime 227719 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,4217]},
    .lucas {root := 3, primeFactors := [2,17,31]}])

private lemma pr21p242999 : Nat.Prime 242999 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,7,17,1021]}])

private lemma pr21p1194659 : Nat.Prime 1194659 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,17,41,857]}])

private lemma pr21p2489183 : Nat.Prime 2489183 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,1244591]},
    .lucas {root := 58, primeFactors := [2,5,124459]},
    .lucas {root := 3, primeFactors := [2,3,20743]},
    .lucas {root := 5, primeFactors := [2,3,3457]},
    .lucas {root := 7, primeFactors := [2,3]}])

private lemma pr21p4968283 : Nat.Prime 4968283 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,11,75277]},
    .lucas {root := 2, primeFactors := [2,3,17,41]}])

private lemma pr21p9291343 : Nat.Prime 9291343 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,19,149,547]}])

private lemma pr21p9353173 : Nat.Prime 9353173 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,839,929]}])

private lemma pr21p27371464717 : Nat.Prime 27371464717 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,2280955393]},
    .lucas {root := 5, primeFactors := [2,3,277,1787]},
    .lucas {root := 2, primeFactors := [2,19,47]}])

private lemma pr21p27374072107 : Nat.Prime 27374072107 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,4562345351]},
    .lucas {root := 7, primeFactors := [2,5,91246907]},
    .lucas {root := 2, primeFactors := [2,45623453]},
    .lucas {root := 2, primeFactors := [2,7,1629409]},
    .lucas {root := 7, primeFactors := [2,3,11,1543]},
    .lucas {root := 5, primeFactors := [2,3,257]}])

private lemma pr21p34345033519 : Nat.Prime 34345033519 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,47,121790899]},
    .lucas {root := 10, primeFactors := [2,3,2255387]},
    .lucas {root := 2, primeFactors := [2,7,71,2269]},
    .lucas {root := 2, primeFactors := [2,3,7]}])

private lemma pr21p34364293279 : Nat.Prime 34364293279 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,613,1334743]},
    .lucas {root := 3, primeFactors := [2,3,149,1493]},
    .lucas {root := 2, primeFactors := [2,373]}])

private lemma pr21p34376809031 : Nat.Prime 34376809031 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,5,229,557,26951]},
    .lucas {root := 7, primeFactors := [2,5,7,11]}])

private lemma pr21p41640169807 : Nat.Prime 41640169807 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,43,53798669]},
    .lucas {root := 2, primeFactors := [2,7,11,24953]},
    .lucas {root := 3, primeFactors := [2,3119]},
    .lucas {root := 7, primeFactors := [2,1559]},
    .lucas {root := 19, primeFactors := [2,19,41]}])

private lemma pr21p41652685559 : Nat.Prime 41652685559 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,11,17,29,31,43,67]}])

private lemma pr21p41669337929 : Nat.Prime 41669337929 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,83,62755027]},
    .lucas {root := 3, primeFactors := [2,3,131,79841]},
    .lucas {root := 3, primeFactors := [2,5,499]}])

private lemma pr21p41671945319 : Nat.Prime 41671945319 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,73,101,2825983]},
    .lucas {root := 3, primeFactors := [2,3,59,887]}])

private lemma pr21p48613738609 : Nat.Prime 48613738609 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,47,193,37217]},
    .lucas {root := 3, primeFactors := [2,1163]},
    .lucas {root := 5, primeFactors := [2,7,83]}])

private lemma pr21p48626254361 : Nat.Prime 48626254361 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,16363,74293]},
    .lucas {root := 2, primeFactors := [2,3,101]},
    .lucas {root := 5, primeFactors := [2,3,41,151]}])

private lemma pr21p48642906731 : Nat.Prime 48642906731 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,11,1171,377633]},
    .lucas {root := 2, primeFactors := [2,3,5,13]},
    .lucas {root := 3, primeFactors := [2,11801]},
    .lucas {root := 3, primeFactors := [2,5,59]}])

private lemma pr21p48645514121 : Nat.Prime 48645514121 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,7,379,458401]},
    .lucas {root := 7, primeFactors := [2,3,5,191]}])

private lemma pr21p55587307411 : Nat.Prime 55587307411 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,5,10133,60953]},
    .lucas {root := 2, primeFactors := [2,17,149]},
    .lucas {root := 3, primeFactors := [2,19,401]}])

private lemma pr21p55599823163 : Nat.Prime 55599823163 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13,2138454737]},
    .lucas {root := 3, primeFactors := [2,11,12150311]},
    .lucas {root := 17, primeFactors := [2,5,19,63949]},
    .lucas {root := 2, primeFactors := [2,3,73]}])

private lemma pr21p55616475533 : Nat.Prime 55616475533 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,709,19610887]},
    .lucas {root := 3, primeFactors := [2,3,3268481]},
    .lucas {root := 3, primeFactors := [2,5,5107]},
    .lucas {root := 2, primeFactors := [2,3,23,37]}])

private lemma pr21p55619082923 : Nat.Prime 55619082923 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13,67,2399,13309]},
    .lucas {root := 11, primeFactors := [2,11,109]},
    .lucas {root := 6, primeFactors := [2,3,1109]},
    .lucas {root := 2, primeFactors := [2,277]}])

lemma mem3311913903 : 3311913903 ∈ A := by
  refine prColumn 3311913903 0 0 4447 (by decide) ?_ ?_ ?_
  · exact prZero (by decide) pr21p55619082923 pr21p27371464717
  · exact prZero (by decide) pr21p48645514121 pr21p34345033519
  · exact prTwo (by decide) (by decide) pr21p41671945319 pr21p4447 pr21p9291343

lemma mem3313217598 : 3313217598 ∈ A := by
  refine prColumn 3313217598 0 28751 8317 (by decide) ?_ ?_ ?_
  · exact prZero (by decide) pr21p55616475533 pr21p27374072107
  · exact prTwo (by decide) (by decide) pr21p48642906731 pr21p28751 pr21p1194659
  · exact prTwo (by decide) (by decide) pr21p41669337929 pr21p8317 pr21p4968283

lemma mem3321543783 : 3321543783 ∈ A := by
  refine prColumn 3321543783 120283 0 16607 (by decide) ?_ ?_ ?_
  · exact prTwo (by decide) (by decide) pr21p55599823163 pr21p120283 pr21p227719
  · exact prZero (by decide) pr21p48626254361 pr21p34364293279
  · exact prTwo (by decide) (by decide) pr21p41652685559 pr21p16607 pr21p2489183

lemma mem3327801659 : 3327801659 ∈ A := by
  refine prColumn 3327801659 112771 0 4421 (by decide) ?_ ?_ ?_
  · exact prTwo (by decide) (by decide) pr21p55587307411 pr21p112771 pr21p242999
  · exact prZero (by decide) pr21p48613738609 pr21p34376809031
  · exact prTwo (by decide) (by decide) pr21p41640169807 pr21p4421 pr21p9353173

end JDN
end
