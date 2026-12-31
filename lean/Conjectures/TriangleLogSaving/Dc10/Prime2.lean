import Mathlib
namespace DC1429

theorem pr88327 : Nat.Prime 88327 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,7,701]}])

theorem pr88337 : Nat.Prime 88337 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5521]},
    .lucas {root := 11, primeFactors := [2,3,5,23]}])

theorem pr88427 : Nat.Prime 88427 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13,19,179]}])

theorem pr88741 : Nat.Prime 88741 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,17,29]}])

theorem pr88771 : Nat.Prime 88771 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,5,11,269]}])

theorem pr89009 : Nat.Prime 89009 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5563]},
    .lucas {root := 2, primeFactors := [2,3,103]}])

theorem pr89101 : Nat.Prime 89101 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,11]}])

theorem pr89293 : Nat.Prime 89293 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,7,1063]},
    .lucas {root := 3, primeFactors := [2,3,59]}])

theorem pr89753 : Nat.Prime 89753 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,13,863]}])

theorem pr89779 : Nat.Prime 89779 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,13,1151]},
    .lucas {root := 17, primeFactors := [2,5,23]}])

theorem pr90017 : Nat.Prime 90017 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,29,97]}])

theorem pr90107 : Nat.Prime 90107 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,45053]},
    .lucas {root := 2, primeFactors := [2,7,1609]},
    .lucas {root := 7, primeFactors := [2,3,67]}])

theorem pr90379 : Nat.Prime 90379 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5021]},
    .lucas {root := 3, primeFactors := [2,5,251]}])

theorem pr90439 : Nat.Prime 90439 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,15073]},
    .lucas {root := 5, primeFactors := [2,3,157]}])

theorem pr91151 : Nat.Prime 91151 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,5,1823]},
    .lucas {root := 5, primeFactors := [2,911]}])

theorem pr91387 : Nat.Prime 91387 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5077]},
    .lucas {root := 2, primeFactors := [2,3,47]}])

theorem pr91499 : Nat.Prime 91499 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,4159]},
    .lucas {root := 3, primeFactors := [2,3,7,11]}])

theorem pr92189 : Nat.Prime 92189 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,19,1213]},
    .lucas {root := 2, primeFactors := [2,3,101]}])

theorem pr92831 : Nat.Prime 92831 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,5,9283]},
    .lucas {root := 2, primeFactors := [2,3,7,13,17]}])

theorem pr93257 : Nat.Prime 93257 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,11657]},
    .lucas {root := 3, primeFactors := [2,31,47]}])

theorem pr93307 : Nat.Prime 93307 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,15551]},
    .lucas {root := 7, primeFactors := [2,5,311]}])

theorem pr93419 : Nat.Prime 93419 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13,3593]},
    .lucas {root := 3, primeFactors := [2,449]}])

theorem pr93497 : Nat.Prime 93497 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,13,29,31]}])

theorem pr93701 : Nat.Prime 93701 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,937]}])

theorem pr93703 : Nat.Prime 93703 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,7,23,97]}])

theorem pr93811 : Nat.Prime 93811 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,53,59]}])

theorem pr93889 : Nat.Prime 93889 := by
  primality (cert := .witnesses [.lucas {root := 14, primeFactors := [2,3,163]}])

theorem pr93967 : Nat.Prime 93967 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,15661]},
    .lucas {root := 2, primeFactors := [2,3,5,29]}])

theorem pr94219 : Nat.Prime 94219 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,41,383]}])

theorem pr94777 : Nat.Prime 94777 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,11,359]}])

theorem pr95107 : Nat.Prime 95107 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,11,131]}])

theorem pr95203 : Nat.Prime 95203 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,41,43]}])

theorem pr95267 : Nat.Prime 95267 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,19,23,109]}])

theorem pr95483 : Nat.Prime 95483 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,47741]},
    .lucas {root := 3, primeFactors := [2,5,7,11,31]}])

theorem pr95707 : Nat.Prime 95707 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,13,409]}])

theorem pr95773 : Nat.Prime 95773 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,23,347]}])

theorem pr95957 : Nat.Prime 95957 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,23,149]}])

theorem pr96959 : Nat.Prime 96959 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,48479]},
    .lucas {root := 7, primeFactors := [2,24239]},
    .lucas {root := 13, primeFactors := [2,12119]},
    .lucas {root := 7, primeFactors := [2,73,83]}])

theorem pr97381 : Nat.Prime 97381 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,541]}])

theorem pr97423 : Nat.Prime 97423 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,13,1249]},
    .lucas {root := 7, primeFactors := [2,3,13]}])

theorem pr97499 : Nat.Prime 97499 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,29,41]}])

theorem pr97673 : Nat.Prime 97673 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,29,421]}])

theorem pr97843 : Nat.Prime 97843 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,23,709]}])

theorem pr97861 : Nat.Prime 97861 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,7,233]}])

theorem pr97987 : Nat.Prime 97987 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,2333]},
    .lucas {root := 2, primeFactors := [2,11,53]}])

theorem pr98251 : Nat.Prime 98251 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,131]}])

theorem pr98347 : Nat.Prime 98347 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,37,443]}])

theorem pr98507 : Nat.Prime 98507 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,49253]},
    .lucas {root := 2, primeFactors := [2,7,1759]},
    .lucas {root := 6, primeFactors := [2,3,293]}])

theorem pr98563 : Nat.Prime 98563 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,16427]},
    .lucas {root := 2, primeFactors := [2,43,191]}])

theorem pr98641 : Nat.Prime 98641 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,3,5,137]}])

theorem pr98711 : Nat.Prime 98711 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,5,9871]},
    .lucas {root := 3, primeFactors := [2,3,5,7,47]}])

theorem pr98887 : Nat.Prime 98887 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,16481]},
    .lucas {root := 6, primeFactors := [2,5,103]}])

theorem pr98893 : Nat.Prime 98893 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,41,67]}])

theorem pr98947 : Nat.Prime 98947 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,23,239]}])

theorem pr99013 : Nat.Prime 99013 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,37,223]}])

theorem pr99041 : Nat.Prime 99041 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,619]}])

theorem pr99439 : Nat.Prime 99439 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,16573]},
    .lucas {root := 2, primeFactors := [2,3,1381]},
    .lucas {root := 2, primeFactors := [2,3,5,23]}])

theorem pr99713 : Nat.Prime 99713 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,19,41]}])

theorem pr99793 : Nat.Prime 99793 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,7,11]}])

theorem pr99881 : Nat.Prime 99881 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,11,227]}])

theorem pr99923 : Nat.Prime 99923 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,47,1063]},
    .lucas {root := 3, primeFactors := [2,3,59]}])

theorem pr100003 : Nat.Prime 100003 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,2381]},
    .lucas {root := 3, primeFactors := [2,5,7,17]}])

theorem pr100057 : Nat.Prime 100057 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,11,379]}])

theorem pr100213 : Nat.Prime 100213 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,1193]},
    .lucas {root := 3, primeFactors := [2,149]}])

theorem pr100621 : Nat.Prime 100621 := by
  primality (cert := .witnesses [.lucas {root := 18, primeFactors := [2,3,5,13,43]}])

theorem pr100769 : Nat.Prime 100769 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,47,67]}])

theorem pr100913 : Nat.Prime 100913 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,17,53]}])

theorem pr101063 : Nat.Prime 101063 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,13,23]}])

theorem pr101449 : Nat.Prime 101449 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,1409]},
    .lucas {root := 3, primeFactors := [2,11]}])

theorem pr101603 : Nat.Prime 101603 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,37,1373]},
    .lucas {root := 2, primeFactors := [2,7]}])

theorem pr101719 : Nat.Prime 101719 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5651]},
    .lucas {root := 2, primeFactors := [2,5,113]}])

theorem pr101999 : Nat.Prime 101999 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,13,3923]},
    .lucas {root := 2, primeFactors := [2,37,53]}])

theorem pr102191 : Nat.Prime 102191 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,5,11,929]}])

theorem pr102293 : Nat.Prime 102293 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,107,239]}])

theorem pr102481 : Nat.Prime 102481 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,5,7,61]}])

theorem pr102677 : Nat.Prime 102677 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,19,193]}])

theorem pr102953 : Nat.Prime 102953 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,17,757]}])

theorem pr103289 : Nat.Prime 103289 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,12911]},
    .lucas {root := 23, primeFactors := [2,5,1291]},
    .lucas {root := 2, primeFactors := [2,3,5,43]}])

theorem pr103841 : Nat.Prime 103841 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,11,59]}])

theorem pr104311 : Nat.Prime 104311 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,19,61]}])

theorem pr104393 : Nat.Prime 104393 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,13049]},
    .lucas {root := 3, primeFactors := [2,7,233]}])

theorem pr104471 : Nat.Prime 104471 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,5,31,337]}])

theorem pr104561 : Nat.Prime 104561 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,1307]},
    .lucas {root := 2, primeFactors := [2,653]}])

theorem pr104761 : Nat.Prime 104761 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,97]}])

theorem pr104933 : Nat.Prime 104933 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,37,709]}])

theorem pr105701 : Nat.Prime 105701 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,7,151]}])

theorem pr105913 : Nat.Prime 105913 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,1471]},
    .lucas {root := 6, primeFactors := [2,3,5,7]}])

theorem pr106087 : Nat.Prime 106087 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,17681]},
    .lucas {root := 3, primeFactors := [2,5,13,17]}])

theorem pr106123 : Nat.Prime 106123 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,23,769]}])

theorem pr106363 : Nat.Prime 106363 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,19,311]}])

theorem pr106397 : Nat.Prime 106397 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,67,397]}])

theorem pr106663 : Nat.Prime 106663 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,29,613]}])

theorem pr106853 : Nat.Prime 106853 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,26713]},
    .lucas {root := 10, primeFactors := [2,3,7,53]}])

theorem pr106961 : Nat.Prime 106961 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,7,191]}])

theorem pr107119 : Nat.Prime 107119 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,11,541]}])

theorem pr107201 : Nat.Prime 107201 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,5,67]}])

theorem pr107377 : Nat.Prime 107377 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,2237]},
    .lucas {root := 2, primeFactors := [2,13,43]}])

theorem pr107507 : Nat.Prime 107507 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,1097]},
    .lucas {root := 3, primeFactors := [2,137]}])

theorem pr107647 : Nat.Prime 107647 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,7,11,233]}])

theorem pr107981 : Nat.Prime 107981 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,5399]},
    .lucas {root := 7, primeFactors := [2,2699]},
    .lucas {root := 2, primeFactors := [2,19,71]}])

theorem pr108107 : Nat.Prime 108107 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,191,283]}])

theorem pr108109 : Nat.Prime 108109 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,11,13]}])

theorem pr108233 : Nat.Prime 108233 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,83,163]}])

theorem pr108769 : Nat.Prime 108769 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,11,103]}])

theorem pr109171 : Nat.Prime 109171 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,1213]},
    .lucas {root := 2, primeFactors := [2,3,101]}])

theorem pr110431 : Nat.Prime 110431 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,409]}])

theorem pr110587 : Nat.Prime 110587 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,2633]},
    .lucas {root := 3, primeFactors := [2,7,47]}])

theorem pr110647 : Nat.Prime 110647 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,683]}])

theorem pr111121 : Nat.Prime 111121 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,463]}])

theorem pr111149 : Nat.Prime 111149 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,37,751]}])

theorem pr111323 : Nat.Prime 111323 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,55661]},
    .lucas {root := 2, primeFactors := [2,5,11,23]}])

theorem pr111493 : Nat.Prime 111493 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,19,163]}])

theorem pr111857 : Nat.Prime 111857 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,6991]},
    .lucas {root := 6, primeFactors := [2,3,5,233]}])

theorem pr111997 : Nat.Prime 111997 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,17,61]}])

theorem pr112207 : Nat.Prime 112207 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,18701]},
    .lucas {root := 2, primeFactors := [2,5,11,17]}])

theorem pr112583 : Nat.Prime 112583 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,181,311]}])

theorem pr112603 : Nat.Prime 112603 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,383]}])

theorem pr112771 : Nat.Prime 112771 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,7,179]}])

theorem pr112859 : Nat.Prime 112859 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,73,773]}])

theorem pr113159 : Nat.Prime 113159 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,29,1951]},
    .lucas {root := 3, primeFactors := [2,3,5,13]}])

theorem pr113899 : Nat.Prime 113899 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,41,463]}])

theorem pr114229 : Nat.Prime 114229 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,19,167]}])

theorem pr114451 : Nat.Prime 114451 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,7,109]}])

theorem pr114761 : Nat.Prime 114761 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,19,151]}])

theorem pr114781 : Nat.Prime 114781 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,1913]},
    .lucas {root := 3, primeFactors := [2,239]}])

theorem pr114847 : Nat.Prime 114847 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,19141]},
    .lucas {root := 2, primeFactors := [2,3,5,11,29]}])

theorem pr115337 : Nat.Prime 115337 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,13,1109]},
    .lucas {root := 2, primeFactors := [2,277]}])

theorem pr115637 : Nat.Prime 115637 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,28909]},
    .lucas {root := 2, primeFactors := [2,3,11,73]}])

theorem pr115981 : Nat.Prime 115981 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,1933]},
    .lucas {root := 5, primeFactors := [2,3,7,23]}])

theorem pr116131 : Nat.Prime 116131 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,7,79]}])

theorem pr116191 : Nat.Prime 116191 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,1291]},
    .lucas {root := 2, primeFactors := [2,3,5,43]}])

theorem pr116371 : Nat.Prime 116371 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,5,431]}])

theorem pr116689 : Nat.Prime 116689 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,11,13,17]}])

theorem pr116969 : Nat.Prime 116969 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,14621]},
    .lucas {root := 2, primeFactors := [2,5,17,43]}])

theorem pr117101 : Nat.Prime 117101 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,1171]},
    .lucas {root := 2, primeFactors := [2,3,5,13]}])

theorem pr117251 : Nat.Prime 117251 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,7,67]}])

theorem pr117701 : Nat.Prime 117701 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,11,107]}])

theorem pr118361 : Nat.Prime 118361 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,11,269]}])

theorem pr119321 : Nat.Prime 119321 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,19,157]}])

theorem pr119737 : Nat.Prime 119737 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,1663]},
    .lucas {root := 3, primeFactors := [2,3,277]}])

theorem pr119827 : Nat.Prime 119827 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,317]}])

theorem pr120047 : Nat.Prime 120047 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,193,311]}])

theorem pr120233 : Nat.Prime 120233 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,19,113]}])

theorem pr120413 : Nat.Prime 120413 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,30103]},
    .lucas {root := 3, primeFactors := [2,3,29,173]}])

theorem pr120511 : Nat.Prime 120511 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,13,103]}])

theorem pr120823 : Nat.Prime 120823 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,13,1549]},
    .lucas {root := 2, primeFactors := [2,3,43]}])

theorem pr120917 : Nat.Prime 120917 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,19,37,43]}])

theorem pr121019 : Nat.Prime 121019 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,60509]},
    .lucas {root := 2, primeFactors := [2,7,2161]},
    .lucas {root := 23, primeFactors := [2,3,5]}])

theorem pr122203 : Nat.Prime 122203 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,31,73]}])

theorem pr122497 : Nat.Prime 122497 := by
  primality (cert := .witnesses [.lucas {root := 15, primeFactors := [2,3,11,29]}])

theorem pr122579 : Nat.Prime 122579 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,167,367]}])

theorem pr122869 : Nat.Prime 122869 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,3413]},
    .lucas {root := 2, primeFactors := [2,853]}])

theorem pr123217 : Nat.Prime 123217 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,17,151]}])

theorem pr123757 : Nat.Prime 123757 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,10313]},
    .lucas {root := 3, primeFactors := [2,1289]},
    .lucas {root := 6, primeFactors := [2,7,23]}])

theorem pr123803 : Nat.Prime 123803 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,7,37,239]}])

theorem pr124529 : Nat.Prime 124529 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,43,181]}])

theorem pr125261 : Nat.Prime 125261 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,6263]},
    .lucas {root := 5, primeFactors := [2,31,101]}])

theorem pr125651 : Nat.Prime 125651 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,7,359]}])

theorem pr125927 : Nat.Prime 125927 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,79,797]}])

theorem pr126011 : Nat.Prime 126011 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,12601]},
    .lucas {root := 11, primeFactors := [2,3,5,7]}])

theorem pr126323 : Nat.Prime 126323 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,1289]},
    .lucas {root := 6, primeFactors := [2,7,23]}])

theorem pr126337 : Nat.Prime 126337 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,7,47]}])

theorem pr126613 : Nat.Prime 126613 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,3517]},
    .lucas {root := 2, primeFactors := [2,3,293]}])

theorem pr126743 : Nat.Prime 126743 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,7,11,823]}])

theorem pr126757 : Nat.Prime 126757 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,503]}])

theorem pr127139 : Nat.Prime 127139 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,5779]},
    .lucas {root := 2, primeFactors := [2,3,107]}])

theorem pr127217 : Nat.Prime 127217 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7951]},
    .lucas {root := 6, primeFactors := [2,3,5,53]}])

theorem pr127301 : Nat.Prime 127301 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,19,67]}])

theorem pr127849 : Nat.Prime 127849 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,7,761]}])

theorem pr128239 : Nat.Prime 128239 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,11,29,67]}])

theorem pr129169 : Nat.Prime 129169 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,13,23]}])

theorem pr129887 : Nat.Prime 129887 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,101,643]}])

theorem pr130027 : Nat.Prime 130027 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,13,1667]},
    .lucas {root := 2, primeFactors := [2,7,17]}])

theorem pr130477 : Nat.Prime 130477 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,83,131]}])

theorem pr130687 : Nat.Prime 130687 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,23,947]}])

theorem pr130811 : Nat.Prime 130811 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,103,127]}])

theorem pr131797 : Nat.Prime 131797 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,7,523]}])

theorem pr131899 : Nat.Prime 131899 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,13,19,89]}])

theorem pr132137 : Nat.Prime 132137 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,83,199]}])

theorem pr132469 : Nat.Prime 132469 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,7,19,83]}])

theorem pr132523 : Nat.Prime 132523 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,13,1699]},
    .lucas {root := 3, primeFactors := [2,3,283]}])

theorem pr132763 : Nat.Prime 132763 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,7,29,109]}])

theorem pr133201 : Nat.Prime 133201 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,5,37]}])

theorem pr133277 : Nat.Prime 133277 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,13,233]}])

theorem pr133583 : Nat.Prime 133583 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,66791]},
    .lucas {root := 7, primeFactors := [2,5,6679]},
    .lucas {root := 7, primeFactors := [2,3,7,53]}])

theorem pr134053 : Nat.Prime 134053 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,11171]},
    .lucas {root := 2, primeFactors := [2,5,1117]},
    .lucas {root := 2, primeFactors := [2,3,31]}])

theorem pr134287 : Nat.Prime 134287 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,22381]},
    .lucas {root := 10, primeFactors := [2,3,5,373]}])

theorem pr134839 : Nat.Prime 134839 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,11,227]}])

theorem pr135697 : Nat.Prime 135697 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,11,257]}])

theorem pr136193 : Nat.Prime 136193 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,19]}])

theorem pr136351 : Nat.Prime 136351 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,101]}])

theorem pr136361 : Nat.Prime 136361 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,7,487]}])

theorem pr136417 : Nat.Prime 136417 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,7,29]}])

theorem pr136481 : Nat.Prime 136481 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,853]}])

theorem pr137359 : Nat.Prime 137359 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,13,587]}])

theorem pr137507 : Nat.Prime 137507 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,197,349]}])

theorem pr138113 : Nat.Prime 138113 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,13,83]}])

theorem pr138629 : Nat.Prime 138629 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,4951]},
    .lucas {root := 6, primeFactors := [2,3,5,11]}])

theorem pr138799 : Nat.Prime 138799 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,11,701]}])

theorem pr138937 : Nat.Prime 138937 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,7,827]}])

theorem pr139021 : Nat.Prime 139021 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,7,331]}])

theorem pr140167 : Nat.Prime 140167 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,13,599]}])

theorem pr140407 : Nat.Prime 140407 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,7,3343]},
    .lucas {root := 5, primeFactors := [2,3,557]}])

theorem pr140629 : Nat.Prime 140629 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,11719]},
    .lucas {root := 6, primeFactors := [2,3,7,31]}])

theorem pr140683 : Nat.Prime 140683 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,23447]},
    .lucas {root := 5, primeFactors := [2,19,617]}])

theorem pr140689 : Nat.Prime 140689 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,977]}])

theorem pr140717 : Nat.Prime 140717 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,127,277]}])

theorem pr140863 : Nat.Prime 140863 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,17,1381]},
    .lucas {root := 2, primeFactors := [2,3,5,23]}])

theorem pr141677 : Nat.Prime 141677 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,35419]},
    .lucas {root := 2, primeFactors := [2,3,5903]},
    .lucas {root := 5, primeFactors := [2,13,227]}])

theorem pr142327 : Nat.Prime 142327 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7907]},
    .lucas {root := 2, primeFactors := [2,59,67]}])

theorem pr142799 : Nat.Prime 142799 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,71399]},
    .lucas {root := 11, primeFactors := [2,29,1231]},
    .lucas {root := 3, primeFactors := [2,3,5,41]}])

theorem pr143503 : Nat.Prime 143503 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,23917]},
    .lucas {root := 2, primeFactors := [2,3,1993]},
    .lucas {root := 5, primeFactors := [2,3,83]}])

theorem pr143779 : Nat.Prime 143779 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,31,773]}])

theorem pr144203 : Nat.Prime 144203 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,72101]},
    .lucas {root := 2, primeFactors := [2,5,7,103]}])

theorem pr144413 : Nat.Prime 144413 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,79,457]}])

theorem pr144671 : Nat.Prime 144671 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,5,17,23,37]}])

theorem pr145361 : Nat.Prime 145361 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,23,79]}])

theorem pr145531 : Nat.Prime 145531 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,7,11]}])

theorem pr146677 : Nat.Prime 146677 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,17,719]}])

theorem pr146681 : Nat.Prime 146681 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,19,193]}])

theorem pr146767 : Nat.Prime 146767 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,61,401]}])

theorem pr146987 : Nat.Prime 146987 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,10499]},
    .lucas {root := 2, primeFactors := [2,29,181]}])

theorem pr147097 : Nat.Prime 147097 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,227]}])

theorem pr147253 : Nat.Prime 147253 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,1753]},
    .lucas {root := 7, primeFactors := [2,3,73]}])

theorem pr147341 : Nat.Prime 147341 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,53,139]}])

theorem pr147353 : Nat.Prime 147353 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,113,163]}])

theorem pr147377 : Nat.Prime 147377 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,61,151]}])

theorem pr147671 : Nat.Prime 147671 := by
  primality (cert := .witnesses [.lucas {root := 29, primeFactors := [2,5,14767]},
    .lucas {root := 3, primeFactors := [2,3,23,107]}])

theorem pr147769 : Nat.Prime 147769 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,47,131]}])

theorem pr148243 : Nat.Prime 148243 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,31,797]}])

theorem pr148361 : Nat.Prime 148361 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,3709]},
    .lucas {root := 2, primeFactors := [2,3,103]}])

theorem pr148781 : Nat.Prime 148781 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,43,173]}])

theorem pr148957 : Nat.Prime 148957 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,12413]},
    .lucas {root := 2, primeFactors := [2,29,107]}])

theorem pr149423 : Nat.Prime 149423 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,7,13,821]}])

theorem pr150247 : Nat.Prime 150247 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,17,491]}])

theorem pr151273 : Nat.Prime 151273 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,11,191]}])

theorem pr151381 : Nat.Prime 151381 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,29]}])

theorem pr151477 : Nat.Prime 151477 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,13,971]}])

theorem pr152123 : Nat.Prime 152123 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,23,3307]},
    .lucas {root := 2, primeFactors := [2,3,19,29]}])

theorem pr152249 : Nat.Prime 152249 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,19031]},
    .lucas {root := 11, primeFactors := [2,5,11,173]}])

theorem pr152377 : Nat.Prime 152377 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,7,907]}])

theorem pr152563 : Nat.Prime 152563 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,47,541]}])

theorem pr152717 : Nat.Prime 152717 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,73,523]}])

theorem pr153107 : Nat.Prime 153107 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,37,2069]},
    .lucas {root := 2, primeFactors := [2,11,47]}])

theorem pr153277 : Nat.Prime 153277 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,53,241]}])

theorem pr153733 : Nat.Prime 153733 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,23,557]}])

theorem pr154061 : Nat.Prime 154061 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,7703]},
    .lucas {root := 5, primeFactors := [2,3851]},
    .lucas {root := 2, primeFactors := [2,5,7,11]}])

theorem pr154823 : Nat.Prime 154823 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,199,389]}])

theorem pr155777 : Nat.Prime 155777 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,1217]},
    .lucas {root := 3, primeFactors := [2,19]}])

theorem pr155783 : Nat.Prime 155783 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,11,73,97]}])

theorem pr155891 : Nat.Prime 155891 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,7,17,131]}])

theorem pr157103 : Nat.Prime 157103 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,11,37,193]}])

theorem pr157253 : Nat.Prime 157253 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,39313]},
    .lucas {root := 10, primeFactors := [2,3,7,13]}])

theorem pr159023 : Nat.Prime 159023 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,23,3457]},
    .lucas {root := 7, primeFactors := [2,3]}])

theorem pr159193 : Nat.Prime 159193 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,11,67]}])

theorem pr159437 : Nat.Prime 159437 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,23,1733]},
    .lucas {root := 2, primeFactors := [2,433]}])

theorem pr160753 : Nat.Prime 160753 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,17,197]}])

theorem pr160841 : Nat.Prime 160841 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,4021]},
    .lucas {root := 2, primeFactors := [2,3,5,67]}])

theorem pr161387 : Nat.Prime 161387 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,19,31,137]}])

theorem pr161977 : Nat.Prime 161977 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,17,397]}])

theorem pr162091 : Nat.Prime 162091 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,1801]},
    .lucas {root := 11, primeFactors := [2,3,5]}])

theorem pr163883 : Nat.Prime 163883 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,67,1223]},
    .lucas {root := 5, primeFactors := [2,13,47]}])

theorem pr164089 : Nat.Prime 164089 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,43,53]}])

theorem pr164341 : Nat.Prime 164341 := by
  primality (cert := .witnesses [.lucas {root := 18, primeFactors := [2,3,5,11,83]}])

theorem pr165343 : Nat.Prime 165343 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,17,1621]},
    .lucas {root := 2, primeFactors := [2,3,5]}])

theorem pr165463 : Nat.Prime 165463 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,11,23,109]}])

theorem pr165707 : Nat.Prime 165707 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,29,2857]},
    .lucas {root := 11, primeFactors := [2,3,7,17]}])

theorem pr166063 : Nat.Prime 166063 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,13,2129]},
    .lucas {root := 3, primeFactors := [2,7,19]}])

theorem pr166349 : Nat.Prime 166349 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,13,457]}])

theorem pr166597 : Nat.Prime 166597 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,13883]},
    .lucas {root := 2, primeFactors := [2,11,631]}])

theorem pr167801 : Nat.Prime 167801 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,839]}])

theorem pr168127 : Nat.Prime 168127 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,7,4003]},
    .lucas {root := 2, primeFactors := [2,3,23,29]}])

theorem pr169471 : Nat.Prime 169471 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,7,269]}])

theorem pr169667 : Nat.Prime 169667 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,12119]},
    .lucas {root := 7, primeFactors := [2,73,83]}])

theorem pr169933 : Nat.Prime 169933 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,17]}])

theorem pr170353 : Nat.Prime 170353 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,7,13]}])

theorem pr171637 : Nat.Prime 171637 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,14303]},
    .lucas {root := 5, primeFactors := [2,7151]},
    .lucas {root := 7, primeFactors := [2,5,11,13]}])

theorem pr172673 : Nat.Prime 172673 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,19,71]}])

theorem pr172849 : Nat.Prime 172849 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,13,277]}])

theorem pr172933 : Nat.Prime 172933 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,14411]},
    .lucas {root := 2, primeFactors := [2,5,11,131]}])

theorem pr173053 : Nat.Prime 173053 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,11,19,23]}])

theorem pr175211 : Nat.Prime 175211 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,5,7,2503]},
    .lucas {root := 3, primeFactors := [2,3,139]}])

theorem pr175349 : Nat.Prime 175349 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,59,743]}])

theorem pr175633 : Nat.Prime 175633 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,3659]},
    .lucas {root := 2, primeFactors := [2,31,59]}])

theorem pr175687 : Nat.Prime 175687 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,7,47,89]}])

theorem pr175961 : Nat.Prime 175961 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,53,83]}])

theorem pr176597 : Nat.Prime 176597 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,17,53]}])

theorem pr177101 : Nat.Prime 177101 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,7,11,23]}])

theorem pr177487 : Nat.Prime 177487 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,29581]},
    .lucas {root := 10, primeFactors := [2,3,5,17,29]}])

theorem pr177511 : Nat.Prime 177511 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,61,97]}])

theorem pr178183 : Nat.Prime 178183 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,19,521]}])

theorem pr178361 : Nat.Prime 178361 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,7,13]}])

theorem pr178621 : Nat.Prime 178621 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,5,13,229]}])

theorem pr178817 : Nat.Prime 178817 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,11,127]}])

theorem pr179107 : Nat.Prime 179107 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,29851]},
    .lucas {root := 2, primeFactors := [2,3,5,199]}])

theorem pr180043 : Nat.Prime 180043 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,37,811]}])

theorem pr182209 : Nat.Prime 182209 := by
  primality (cert := .witnesses [.lucas {root := 14, primeFactors := [2,3,13,73]}])

theorem pr182339 : Nat.Prime 182339 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13,7013]},
    .lucas {root := 2, primeFactors := [2,1753]},
    .lucas {root := 7, primeFactors := [2,3,73]}])

theorem pr182851 : Nat.Prime 182851 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,23,53]}])

theorem pr182957 : Nat.Prime 182957 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,53,863]}])

theorem pr183959 : Nat.Prime 183959 := by
  primality (cert := .witnesses [.lucas {root := 19, primeFactors := [2,19,47,103]}])

theorem pr185177 : Nat.Prime 185177 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,79,293]}])

theorem pr185987 : Nat.Prime 185987 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,92993]},
    .lucas {root := 3, primeFactors := [2,1453]},
    .lucas {root := 2, primeFactors := [2,3,11]}])

theorem pr186259 : Nat.Prime 186259 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,37,839]}])

theorem pr186859 : Nat.Prime 186859 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,1483]},
    .lucas {root := 2, primeFactors := [2,3,13,19]}])

theorem pr187373 : Nat.Prime 187373 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,139,337]}])

theorem pr188317 : Nat.Prime 188317 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5231]},
    .lucas {root := 7, primeFactors := [2,5,523]}])

theorem pr188473 : Nat.Prime 188473 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,7853]},
    .lucas {root := 2, primeFactors := [2,13,151]}])

theorem pr188863 : Nat.Prime 188863 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,31477]},
    .lucas {root := 6, primeFactors := [2,3,43,61]}])

theorem pr188911 : Nat.Prime 188911 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,2099]},
    .lucas {root := 2, primeFactors := [2,1049]},
    .lucas {root := 3, primeFactors := [2,131]}])

theorem pr189067 : Nat.Prime 189067 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,31511]},
    .lucas {root := 7, primeFactors := [2,5,23,137]}])

theorem pr189353 : Nat.Prime 189353 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,23669]},
    .lucas {root := 2, primeFactors := [2,61,97]}])

theorem pr190063 : Nat.Prime 190063 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,10559]},
    .lucas {root := 23, primeFactors := [2,5279]},
    .lucas {root := 7, primeFactors := [2,7,13,29]}])

theorem pr190909 : Nat.Prime 190909 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5303]},
    .lucas {root := 5, primeFactors := [2,11,241]}])

theorem pr191021 : Nat.Prime 191021 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,9551]},
    .lucas {root := 11, primeFactors := [2,5,191]}])

theorem pr191249 : Nat.Prime 191249 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,11953]},
    .lucas {root := 5, primeFactors := [2,3,83]}])

theorem pr191837 : Nat.Prime 191837 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,199,241]}])

theorem pr192547 : Nat.Prime 192547 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,19,563]}])

theorem pr193741 : Nat.Prime 193741 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,3229]},
    .lucas {root := 6, primeFactors := [2,3,269]}])

theorem pr194027 : Nat.Prime 194027 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,13859]},
    .lucas {root := 2, primeFactors := [2,13,41]}])

theorem pr196271 : Nat.Prime 196271 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,5,19,1033]},
    .lucas {root := 5, primeFactors := [2,3,43]}])

theorem pr196901 : Nat.Prime 196901 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,11,179]}])

theorem pr197123 : Nat.Prime 197123 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,98561]},
    .lucas {root := 3, primeFactors := [2,5,7,11]}])

theorem pr197609 : Nat.Prime 197609 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,17,1453]},
    .lucas {root := 2, primeFactors := [2,3,11]}])

theorem pr197651 : Nat.Prime 197651 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,59,67]}])

theorem pr197683 : Nat.Prime 197683 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,47,701]}])

theorem pr198139 : Nat.Prime 198139 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,33023]},
    .lucas {root := 5, primeFactors := [2,11,19,79]}])

theorem pr198463 : Nat.Prime 198463 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,11,31,97]}])

theorem pr198953 : Nat.Prime 198953 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,13,1913]},
    .lucas {root := 3, primeFactors := [2,239]}])

theorem pr199151 : Nat.Prime 199151 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,5,7,569]}])

theorem pr199483 : Nat.Prime 199483 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,33247]},
    .lucas {root := 5, primeFactors := [2,3,1847]},
    .lucas {root := 5, primeFactors := [2,13,71]}])

theorem pr199933 : Nat.Prime 199933 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,16661]},
    .lucas {root := 10, primeFactors := [2,5,7,17]}])

theorem pr200041 : Nat.Prime 200041 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,5,1667]},
    .lucas {root := 2, primeFactors := [2,7,17]}])

theorem pr200131 : Nat.Prime 200131 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,7,953]}])

theorem pr200861 : Nat.Prime 200861 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,11,83]}])

theorem pr201599 : Nat.Prime 201599 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,100799]},
    .lucas {root := 17, primeFactors := [2,101,499]}])

theorem pr202879 : Nat.Prime 202879 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,13,17]}])

theorem pr203627 : Nat.Prime 203627 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,17,53,113]}])

theorem pr204443 : Nat.Prime 204443 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,7,17,859]}])

theorem pr204521 : Nat.Prime 204521 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,5113]},
    .lucas {root := 19, primeFactors := [2,3,71]}])

theorem pr204583 : Nat.Prime 204583 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,7,4871]},
    .lucas {root := 11, primeFactors := [2,5,487]}])

theorem pr204733 : Nat.Prime 204733 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,11,47]}])

theorem pr204857 : Nat.Prime 204857 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,29,883]}])

theorem pr205529 : Nat.Prime 205529 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,23,1117]},
    .lucas {root := 2, primeFactors := [2,3,31]}])

theorem pr205703 : Nat.Prime 205703 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,7,2099]},
    .lucas {root := 2, primeFactors := [2,1049]},
    .lucas {root := 3, primeFactors := [2,131]}])

theorem pr207197 : Nat.Prime 207197 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,17,277]}])

theorem pr207341 : Nat.Prime 207341 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,7,1481]},
    .lucas {root := 3, primeFactors := [2,5,37]}])

theorem pr207569 : Nat.Prime 207569 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,12973]},
    .lucas {root := 14, primeFactors := [2,3,23,47]}])

theorem pr207593 : Nat.Prime 207593 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,11,337]}])

theorem pr207719 : Nat.Prime 207719 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,7,37,401]}])

theorem pr207763 : Nat.Prime 207763 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,31,1117]},
    .lucas {root := 2, primeFactors := [2,3,31]}])

theorem pr208631 : Nat.Prime 208631 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,5,31,673]}])

theorem pr208837 : Nat.Prime 208837 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5801]},
    .lucas {root := 3, primeFactors := [2,5,29]}])

theorem pr209669 : Nat.Prime 209669 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,23,43,53]}])

theorem pr210401 : Nat.Prime 210401 := by
  primality (cert := .witnesses [.lucas {root := 15, primeFactors := [2,5,263]}])

theorem pr210823 : Nat.Prime 210823 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,41,857]}])

theorem pr210967 : Nat.Prime 210967 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,5023]},
    .lucas {root := 3, primeFactors := [2,3,31]}])

theorem pr211711 : Nat.Prime 211711 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,5,7057]},
    .lucas {root := 5, primeFactors := [2,3,7]}])

theorem pr212987 : Nat.Prime 212987 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,109,977]}])

theorem pr213029 : Nat.Prime 213029 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,19,2803]},
    .lucas {root := 2, primeFactors := [2,3,467]}])

theorem pr213253 : Nat.Prime 213253 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,13,1367]},
    .lucas {root := 5, primeFactors := [2,683]}])

theorem pr213533 : Nat.Prime 213533 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,23,211]}])

end DC1429
