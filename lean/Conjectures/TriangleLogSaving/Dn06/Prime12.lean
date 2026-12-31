import Conjectures.TriangleLogSaving.Dn06.ColumnSpec

open Finset DN03
open scoped Classical
noncomputable section
namespace JDN


private lemma pr12p4391 : Nat.Prime 4391 := by
  primality (cert := .witnesses [.lucas {root := 14, primeFactors := [2,5,439]}])

private lemma pr12p5503 : Nat.Prime 5503 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,131]}])

private lemma pr12p31649 : Nat.Prime 31649 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,23,43]}])

private lemma pr12p1066111 : Nat.Prime 1066111 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,35537]},
    .lucas {root := 3, primeFactors := [2,2221]},
    .lucas {root := 2, primeFactors := [2,3,5,37]}])

private lemma pr12p4868819 : Nat.Prime 4868819 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,97,25097]},
    .lucas {root := 3, primeFactors := [2,3137]},
    .lucas {root := 3, primeFactors := [2,7]}])

private lemma pr12p9275561 : Nat.Prime 9275561 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,7,157,211]}])

private lemma pr12p26767778237 : Nat.Prime 26767778237 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,6691944559]},
    .lucas {root := 3, primeFactors := [2,3,13,85794161]},
    .lucas {root := 3, primeFactors := [2,5,173,6199]},
    .lucas {root := 3, primeFactors := [2,3,1033]},
    .lucas {root := 5, primeFactors := [2,3,43]}])

private lemma pr12p26781850747 : Nat.Prime 26781850747 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,70851457]},
    .lucas {root := 10, primeFactors := [2,3,13,19,83]}])

private lemma pr12p33755419549 : Nat.Prime 33755419549 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,312550181]},
    .lucas {root := 3, primeFactors := [2,5,277,56417]},
    .lucas {root := 3, primeFactors := [2,41,43]}])

private lemma pr12p33766679759 : Nat.Prime 33766679759 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,7,313,7705769]},
    .lucas {root := 3, primeFactors := [2,7,37,3719]},
    .lucas {root := 7, primeFactors := [2,11,13]}])

private lemma pr12p40714915841 : Nat.Prime 40714915841 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,1988033]},
    .lucas {root := 3, primeFactors := [2,31063]},
    .lucas {root := 3, primeFactors := [2,3,31,167]}])

private lemma pr12p40740248561 : Nat.Prime 40740248561 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,11,46295737]},
    .lucas {root := 5, primeFactors := [2,3,1928989]},
    .lucas {root := 6, primeFactors := [2,3,53,337]}])

private lemma pr12p42250299079 : Nat.Prime 42250299079 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,13,5021,107881]},
    .lucas {root := 3, primeFactors := [2,5,251]},
    .lucas {root := 23, primeFactors := [2,3,5,29,31]}])

private lemma pr12p42261559289 : Nat.Prime 42261559289 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,13,379,659,1627]},
    .lucas {root := 3, primeFactors := [2,3,271]}])

private lemma pr12p42275631799 : Nat.Prime 42275631799 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,31,137,553013]},
    .lucas {root := 2, primeFactors := [2,23,6011]},
    .lucas {root := 2, primeFactors := [2,5,601]}])

private lemma pr12p49223867881 : Nat.Prime 49223867881 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,11,17,73,151,199]}])

private lemma pr12p49235128091 : Nat.Prime 49235128091 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,5,53813,91493]},
    .lucas {root := 2, primeFactors := [2,11,1223]},
    .lucas {root := 5, primeFactors := [2,13,47]},
    .lucas {root := 2, primeFactors := [2,89,257]}])

private lemma pr12p49249200601 : Nat.Prime 49249200601 := by
  primality (cert := .witnesses [.lucas {root := 19, primeFactors := [2,3,5,17,53,30367]},
    .lucas {root := 5, primeFactors := [2,3,7,241]}])

private lemma pr12p56197436683 : Nat.Prime 56197436683 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,53,79,2236981]},
    .lucas {root := 2, primeFactors := [2,3,5,23,1621]},
    .lucas {root := 2, primeFactors := [2,3,5]}])

private lemma pr12p56208696893 : Nat.Prime 56208696893 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,19,739588117]},
    .lucas {root := 5, primeFactors := [2,3,37,541,3079]},
    .lucas {root := 6, primeFactors := [2,3,19]}])

private lemma pr12p56222769403 : Nat.Prime 56222769403 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,379,8241391]},
    .lucas {root := 3, primeFactors := [2,3,5,91571]},
    .lucas {root := 2, primeFactors := [2,5,9157]},
    .lucas {root := 6, primeFactors := [2,3,7,109]}])

lemma mem3010070663 : 3010070663 ∈ A := by
  refine prColumn 3010070663 0 31649 0 (by decide) ?_ ?_ ?_
  · exact prZero (by decide) pr12p56222769403 pr12p26767778237
  · exact prTwo (by decide) (by decide) pr12p49249200601 pr12p31649 pr12p1066111
  · exact prZero (by decide) pr12p42275631799 pr12p40714915841

lemma mem3017106918 : 3017106918 ∈ A := by
  refine prColumn 3017106918 0 0 4391 (by decide) ?_ ?_ ?_
  · exact prZero (by decide) pr12p56208696893 pr12p26781850747
  · exact prZero (by decide) pr12p49235128091 pr12p33755419549
  · exact prTwo (by decide) (by decide) pr12p42261559289 pr12p4391 pr12p9275561

lemma mem3022737023 : 3022737023 ∈ A := by
  refine prColumn 3022737023 5503 0 0 (by decide) ?_ ?_ ?_
  · exact prTwo (by decide) (by decide) pr12p56197436683 pr12p5503 pr12p4868819
  · exact prZero (by decide) pr12p49223867881 pr12p33766679759
  · exact prZero (by decide) pr12p42250299079 pr12p40740248561

end JDN
end
