import Mathlib
namespace DC1429

theorem pr4363 : Nat.Prime 4363 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,727]}])

theorem pr4391 : Nat.Prime 4391 := by
  primality (cert := .witnesses [.lucas {root := 14, primeFactors := [2,5,439]}])

theorem pr4423 : Nat.Prime 4423 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,11,67]}])

theorem pr4441 : Nat.Prime 4441 := by
  primality (cert := .witnesses [.lucas {root := 21, primeFactors := [2,3,5,37]}])

theorem pr4447 : Nat.Prime 4447 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,13,19]}])

theorem pr4463 : Nat.Prime 4463 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,23,97]}])

theorem pr4481 : Nat.Prime 4481 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,7]}])

theorem pr4703 : Nat.Prime 4703 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,2351]},
    .lucas {root := 13, primeFactors := [2,5,47]}])

theorem pr4973 : Nat.Prime 4973 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,113]}])

theorem pr5237 : Nat.Prime 5237 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,11,17]}])

theorem pr5393 : Nat.Prime 5393 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,337]}])

theorem pr5479 : Nat.Prime 5479 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,11,83]}])

theorem pr5503 : Nat.Prime 5503 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,131]}])

theorem pr6029 : Nat.Prime 6029 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,137]}])

theorem pr6199 : Nat.Prime 6199 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,1033]},
    .lucas {root := 5, primeFactors := [2,3,43]}])

theorem pr6203 : Nat.Prime 6203 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,443]}])

theorem pr6481 : Nat.Prime 6481 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5]}])

theorem pr6551 : Nat.Prime 6551 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,5,131]}])

theorem pr6563 : Nat.Prime 6563 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,17,193]}])

theorem pr6653 : Nat.Prime 6653 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,1663]},
    .lucas {root := 3, primeFactors := [2,3,277]}])

theorem pr6691 : Nat.Prime 6691 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,223]}])

theorem pr6863 : Nat.Prime 6863 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,47,73]}])

theorem pr6983 : Nat.Prime 6983 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3491]},
    .lucas {root := 2, primeFactors := [2,5,349]}])

theorem pr7013 : Nat.Prime 7013 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,1753]},
    .lucas {root := 7, primeFactors := [2,3,73]}])

theorem pr7043 : Nat.Prime 7043 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,503]}])

theorem pr7109 : Nat.Prime 7109 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,1777]},
    .lucas {root := 5, primeFactors := [2,3,37]}])

theorem pr7433 : Nat.Prime 7433 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,929]}])

theorem pr7669 : Nat.Prime 7669 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,71]}])

theorem pr7789 : Nat.Prime 7789 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,11,59]}])

theorem pr7867 : Nat.Prime 7867 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,19,23]}])

theorem pr7901 : Nat.Prime 7901 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,79]}])

theorem pr8161 : Nat.Prime 8161 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,17]}])

theorem pr8269 : Nat.Prime 8269 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,13,53]}])

theorem pr8273 : Nat.Prime 8273 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,11,47]}])

theorem pr8627 : Nat.Prime 8627 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,19,227]}])

theorem pr8887 : Nat.Prime 8887 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,1481]},
    .lucas {root := 3, primeFactors := [2,5,37]}])

theorem pr8941 : Nat.Prime 8941 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,149]}])

theorem pr9643 : Nat.Prime 9643 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,1607]},
    .lucas {root := 5, primeFactors := [2,11,73]}])

theorem pr10321 : Nat.Prime 10321 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,43]}])

theorem pr11093 : Nat.Prime 11093 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,47,59]}])

theorem pr11369 : Nat.Prime 11369 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,29]}])

theorem pr11467 : Nat.Prime 11467 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,7,13]}])

theorem pr12161 : Nat.Prime 12161 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,19]}])

theorem pr12277 : Nat.Prime 12277 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,11,31]}])

theorem pr12541 : Nat.Prime 12541 := by
  primality (cert := .witnesses [.lucas {root := 14, primeFactors := [2,3,5,11,19]}])

theorem pr12697 : Nat.Prime 12697 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,23]}])

theorem pr13001 : Nat.Prime 13001 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,13]}])

theorem pr13381 : Nat.Prime 13381 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,5,223]}])

theorem pr13681 : Nat.Prime 13681 := by
  primality (cert := .witnesses [.lucas {root := 22, primeFactors := [2,3,5,19]}])

theorem pr13697 : Nat.Prime 13697 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,107]}])

theorem pr14081 : Nat.Prime 14081 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,11]}])

theorem pr14387 : Nat.Prime 14387 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7193]},
    .lucas {root := 3, primeFactors := [2,29,31]}])

theorem pr14939 : Nat.Prime 14939 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,11,97]}])

theorem pr16453 : Nat.Prime 16453 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,457]}])

theorem pr17669 : Nat.Prime 17669 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,631]}])

theorem pr18143 : Nat.Prime 18143 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,47,193]}])

theorem pr18433 : Nat.Prime 18433 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3]}])

theorem pr19249 : Nat.Prime 19249 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,401]}])

theorem pr19259 : Nat.Prime 19259 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,9629]},
    .lucas {root := 2, primeFactors := [2,29,83]}])

theorem pr19447 : Nat.Prime 19447 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,463]}])

theorem pr21013 : Nat.Prime 21013 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,17,103]}])

theorem pr21023 : Nat.Prime 21023 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,23,457]}])

theorem pr21031 : Nat.Prime 21031 := by
  primality (cert := .witnesses [.lucas {root := 12, primeFactors := [2,3,5,701]}])

theorem pr21323 : Nat.Prime 21323 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,7,1523]},
    .lucas {root := 2, primeFactors := [2,761]}])

theorem pr21341 : Nat.Prime 21341 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,11,97]}])

theorem pr21803 : Nat.Prime 21803 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,991]}])

theorem pr21817 : Nat.Prime 21817 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,101]}])

theorem pr22027 : Nat.Prime 22027 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,3671]},
    .lucas {root := 13, primeFactors := [2,5,367]}])

theorem pr23981 : Nat.Prime 23981 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,11,109]}])

theorem pr29101 : Nat.Prime 29101 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,97]}])

theorem pr30553 : Nat.Prime 30553 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,19,67]}])

theorem pr31081 : Nat.Prime 31081 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,5,7,37]}])

theorem pr31267 : Nat.Prime 31267 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,193]}])

theorem pr32561 : Nat.Prime 32561 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,11,37]}])

theorem pr33529 : Nat.Prime 33529 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,11,127]}])

theorem pr33547 : Nat.Prime 33547 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5591]},
    .lucas {root := 11, primeFactors := [2,5,13,43]}])

theorem pr33851 : Nat.Prime 33851 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,677]}])

theorem pr33941 : Nat.Prime 33941 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,1697]},
    .lucas {root := 3, primeFactors := [2,53]}])

theorem pr34939 : Nat.Prime 34939 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,647]}])

theorem pr35839 : Nat.Prime 35839 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,11,181]}])

theorem pr36779 : Nat.Prime 36779 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,37,71]}])

theorem pr37483 : Nat.Prime 37483 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,6247]},
    .lucas {root := 5, primeFactors := [2,3,347]}])

theorem pr40031 : Nat.Prime 40031 := by
  primality (cert := .witnesses [.lucas {root := 19, primeFactors := [2,5,4003]},
    .lucas {root := 2, primeFactors := [2,3,23,29]}])

theorem pr40961 : Nat.Prime 40961 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5]}])

theorem pr41057 : Nat.Prime 41057 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,1283]},
    .lucas {root := 2, primeFactors := [2,641]}])

theorem pr41177 : Nat.Prime 41177 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5147]},
    .lucas {root := 2, primeFactors := [2,31,83]}])

theorem pr46997 : Nat.Prime 46997 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,31,379]}])

theorem pr48371 : Nat.Prime 48371 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,7,691]}])

theorem pr48859 : Nat.Prime 48859 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,17,479]}])

theorem pr50893 : Nat.Prime 50893 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,4241]},
    .lucas {root := 3, primeFactors := [2,5,53]}])

theorem pr51631 : Nat.Prime 51631 := by
  primality (cert := .witnesses [.lucas {root := 15, primeFactors := [2,3,5,1721]},
    .lucas {root := 3, primeFactors := [2,5,43]}])

theorem pr51991 : Nat.Prime 51991 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,1733]},
    .lucas {root := 2, primeFactors := [2,433]}])

theorem pr54629 : Nat.Prime 54629 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,1951]},
    .lucas {root := 3, primeFactors := [2,3,5,13]}])

theorem pr54907 : Nat.Prime 54907 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,9151]},
    .lucas {root := 3, primeFactors := [2,3,5,61]}])

theorem pr56431 : Nat.Prime 56431 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,11,19]}])

theorem pr56911 : Nat.Prime 56911 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,7,271]}])

theorem pr58579 : Nat.Prime 58579 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,13,751]}])

theorem pr62003 : Nat.Prime 62003 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,29,1069]},
    .lucas {root := 6, primeFactors := [2,3,89]}])

theorem pr62969 : Nat.Prime 62969 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,17,463]}])

theorem pr62971 : Nat.Prime 62971 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,5,2099]},
    .lucas {root := 2, primeFactors := [2,1049]},
    .lucas {root := 3, primeFactors := [2,131]}])

theorem pr63317 : Nat.Prime 63317 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,1439]},
    .lucas {root := 7, primeFactors := [2,719]}])

theorem pr64223 : Nat.Prime 64223 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,163,197]}])

theorem pr67607 : Nat.Prime 67607 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,7,11,439]}])

theorem pr69491 : Nat.Prime 69491 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,6949]},
    .lucas {root := 2, primeFactors := [2,3,193]}])

theorem pr70001 : Nat.Prime 70001 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,7]}])

theorem pr70123 : Nat.Prime 70123 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,13,29,31]}])

theorem pr72031 : Nat.Prime 72031 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,7]}])

theorem pr79201 : Nat.Prime 79201 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,5,11]}])

theorem pr83563 : Nat.Prime 83563 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,19,733]}])

theorem pr89009 : Nat.Prime 89009 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5563]},
    .lucas {root := 2, primeFactors := [2,3,103]}])

theorem pr90439 : Nat.Prime 90439 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,15073]},
    .lucas {root := 5, primeFactors := [2,3,157]}])

theorem pr92227 : Nat.Prime 92227 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,19,809]}])

theorem pr95203 : Nat.Prime 95203 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,41,43]}])

theorem pr99439 : Nat.Prime 99439 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,16573]},
    .lucas {root := 2, primeFactors := [2,3,1381]},
    .lucas {root := 2, primeFactors := [2,3,5,23]}])

theorem pr101449 : Nat.Prime 101449 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,1409]},
    .lucas {root := 3, primeFactors := [2,11]}])

theorem pr101719 : Nat.Prime 101719 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5651]},
    .lucas {root := 2, primeFactors := [2,5,113]}])

theorem pr105557 : Nat.Prime 105557 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,11,2399]},
    .lucas {root := 11, primeFactors := [2,11,109]}])

theorem pr110647 : Nat.Prime 110647 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,683]}])

theorem pr111857 : Nat.Prime 111857 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,6991]},
    .lucas {root := 6, primeFactors := [2,3,5,233]}])

theorem pr116537 : Nat.Prime 116537 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,2081]},
    .lucas {root := 3, primeFactors := [2,5,13]}])

theorem pr116639 : Nat.Prime 116639 := by
  primality (cert := .witnesses [.lucas {root := 19, primeFactors := [2,29,2011]},
    .lucas {root := 3, primeFactors := [2,3,5,67]}])

theorem pr117251 : Nat.Prime 117251 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,7,67]}])

theorem pr118931 : Nat.Prime 118931 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,7,1699]},
    .lucas {root := 3, primeFactors := [2,3,283]}])

theorem pr121019 : Nat.Prime 121019 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,60509]},
    .lucas {root := 2, primeFactors := [2,7,2161]},
    .lucas {root := 23, primeFactors := [2,3,5]}])

theorem pr122011 : Nat.Prime 122011 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,7,83]}])

theorem pr122041 : Nat.Prime 122041 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,113]}])

theorem pr130477 : Nat.Prime 130477 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,83,131]}])

theorem pr135607 : Nat.Prime 135607 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,97,233]}])

theorem pr157103 : Nat.Prime 157103 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,11,37,193]}])

theorem pr159437 : Nat.Prime 159437 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,23,1733]},
    .lucas {root := 2, primeFactors := [2,433]}])

theorem pr160397 : Nat.Prime 160397 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,40099]},
    .lucas {root := 3, primeFactors := [2,3,41,163]}])

theorem pr182851 : Nat.Prime 182851 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,23,53]}])

theorem pr188911 : Nat.Prime 188911 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,2099]},
    .lucas {root := 2, primeFactors := [2,1049]},
    .lucas {root := 3, primeFactors := [2,131]}])

theorem pr190063 : Nat.Prime 190063 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,10559]},
    .lucas {root := 23, primeFactors := [2,5279]},
    .lucas {root := 7, primeFactors := [2,7,13,29]}])

theorem pr203627 : Nat.Prime 203627 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,17,53,113]}])

theorem pr208631 : Nat.Prime 208631 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,5,31,673]}])

theorem pr210347 : Nat.Prime 210347 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,105173]},
    .lucas {root := 2, primeFactors := [2,26293]},
    .lucas {root := 6, primeFactors := [2,3,7,313]}])

theorem pr213613 : Nat.Prime 213613 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,2543]},
    .lucas {root := 5, primeFactors := [2,31,41]}])

theorem pr220553 : Nat.Prime 220553 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,19,1451]},
    .lucas {root := 2, primeFactors := [2,5,29]}])

theorem pr226027 : Nat.Prime 226027 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,29,433]}])

theorem pr227053 : Nat.Prime 227053 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,17,53]}])

theorem pr235661 : Nat.Prime 235661 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,11783]},
    .lucas {root := 5, primeFactors := [2,43,137]}])

theorem pr243391 : Nat.Prime 243391 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,7,19,61]}])

theorem pr258109 : Nat.Prime 258109 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,137,157]}])

theorem pr263651 : Nat.Prime 263651 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,5273]},
    .lucas {root := 3, primeFactors := [2,659]}])

theorem pr267403 : Nat.Prime 267403 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,41,1087]},
    .lucas {root := 3, primeFactors := [2,3,181]}])

theorem pr267419 : Nat.Prime 267419 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,133709]},
    .lucas {root := 2, primeFactors := [2,33427]},
    .lucas {root := 2, primeFactors := [2,3,619]}])

theorem pr272719 : Nat.Prime 272719 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,109,139]}])

theorem pr302921 : Nat.Prime 302921 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,7573]},
    .lucas {root := 2, primeFactors := [2,3,631]}])

theorem pr308003 : Nat.Prime 308003 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,154001]},
    .lucas {root := 3, primeFactors := [2,5,7,11]}])

theorem pr312427 : Nat.Prime 312427 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,17,1021]}])

theorem pr321187 : Nat.Prime 321187 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,199,269]}])

theorem pr330689 : Nat.Prime 330689 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5167]},
    .lucas {root := 6, primeFactors := [2,3,7,41]}])

theorem pr335009 : Nat.Prime 335009 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,19,29]}])

theorem pr340447 : Nat.Prime 340447 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,23,2467]},
    .lucas {root := 2, primeFactors := [2,3,137]}])

theorem pr341269 : Nat.Prime 341269 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,28439]},
    .lucas {root := 11, primeFactors := [2,59,241]}])

theorem pr344843 : Nat.Prime 344843 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,172421]},
    .lucas {root := 2, primeFactors := [2,5,37,233]}])

theorem pr363731 : Nat.Prime 363731 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,36373]},
    .lucas {root := 2, primeFactors := [2,3,7,433]}])

theorem pr372607 : Nat.Prime 372607 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,13,17,281]}])

theorem pr399389 : Nat.Prime 399389 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,29,313]}])

theorem pr414269 : Nat.Prime 414269 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,103567]},
    .lucas {root := 7, primeFactors := [2,3,41,421]}])

theorem pr420349 : Nat.Prime 420349 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,23,1523]},
    .lucas {root := 2, primeFactors := [2,761]}])

theorem pr456607 : Nat.Prime 456607 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,25367]},
    .lucas {root := 5, primeFactors := [2,11,1153]},
    .lucas {root := 5, primeFactors := [2,3]}])

theorem pr461627 : Nat.Prime 461627 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,11,20983]},
    .lucas {root := 3, primeFactors := [2,3,13,269]}])

theorem pr515173 : Nat.Prime 515173 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,6133]},
    .lucas {root := 5, primeFactors := [2,3,7,73]}])

theorem pr525157 : Nat.Prime 525157 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,107,409]}])

theorem pr544471 : Nat.Prime 544471 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,18149]},
    .lucas {root := 2, primeFactors := [2,13,349]}])

theorem pr553411 : Nat.Prime 553411 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,11,13,43]}])

theorem pr557987 : Nat.Prime 557987 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,13,1951]},
    .lucas {root := 3, primeFactors := [2,3,5,13]}])

theorem pr562691 : Nat.Prime 562691 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,56269]},
    .lucas {root := 2, primeFactors := [2,3,521]}])

theorem pr565207 : Nat.Prime 565207 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,94201]},
    .lucas {root := 11, primeFactors := [2,3,5,157]}])

theorem pr582853 : Nat.Prime 582853 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,48571]},
    .lucas {root := 2, primeFactors := [2,3,5,1619]},
    .lucas {root := 2, primeFactors := [2,809]}])

theorem pr592897 : Nat.Prime 592897 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,193]}])

theorem pr608989 : Nat.Prime 608989 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,19,2671]},
    .lucas {root := 7, primeFactors := [2,3,5,89]}])

theorem pr613219 : Nat.Prime 613219 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,102203]},
    .lucas {root := 2, primeFactors := [2,137,373]}])

theorem pr639439 : Nat.Prime 639439 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,17,6269]},
    .lucas {root := 2, primeFactors := [2,1567]},
    .lucas {root := 3, primeFactors := [2,3,29]}])

theorem pr642211 : Nat.Prime 642211 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,21407]},
    .lucas {root := 5, primeFactors := [2,7,11,139]}])

theorem pr651509 : Nat.Prime 651509 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,13,17,67]}])

theorem pr676217 : Nat.Prime 676217 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,181,467]}])

theorem pr692281 : Nat.Prime 692281 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,5,641]}])

theorem pr754223 : Nat.Prime 754223 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,7,17,3169]},
    .lucas {root := 7, primeFactors := [2,3,11]}])

theorem pr762899 : Nat.Prime 762899 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,179,2131]},
    .lucas {root := 2, primeFactors := [2,3,5,71]}])

theorem pr763267 : Nat.Prime 763267 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,17,1069]},
    .lucas {root := 6, primeFactors := [2,3,89]}])

theorem pr836449 : Nat.Prime 836449 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,8713]},
    .lucas {root := 5, primeFactors := [2,3,11]}])

theorem pr847279 : Nat.Prime 847279 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,103,457]}])

theorem pr926689 : Nat.Prime 926689 := by
  primality (cert := .witnesses [.lucas {root := 23, primeFactors := [2,3,7,197]}])

theorem pr932081 : Nat.Prime 932081 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,61,191]}])

theorem pr958669 : Nat.Prime 958669 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,79889]},
    .lucas {root := 3, primeFactors := [2,4993]},
    .lucas {root := 5, primeFactors := [2,3,13]}])

theorem pr996899 : Nat.Prime 996899 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,31,2297]},
    .lucas {root := 5, primeFactors := [2,7,41]}])

theorem pr1008659 : Nat.Prime 1008659 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,72047]},
    .lucas {root := 5, primeFactors := [2,13,17,163]}])

theorem pr1016749 : Nat.Prime 1016749 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,61,463]}])

theorem pr1083107 : Nat.Prime 1083107 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,197,2749]},
    .lucas {root := 6, primeFactors := [2,3,229]}])

theorem pr1111007 : Nat.Prime 1111007 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,13,19,173]}])

theorem pr1117199 : Nat.Prime 1117199 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,558599]},
    .lucas {root := 13, primeFactors := [2,29,9631]},
    .lucas {root := 3, primeFactors := [2,3,5,107]}])

theorem pr1143283 : Nat.Prime 1143283 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,7,163,167]}])

theorem pr1164941 : Nat.Prime 1164941 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,7,53,157]}])

theorem pr1178461 : Nat.Prime 1178461 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,5,6547]},
    .lucas {root := 2, primeFactors := [2,3,1091]},
    .lucas {root := 2, primeFactors := [2,5,109]}])

theorem pr1183093 : Nat.Prime 1183093 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,19,5189]},
    .lucas {root := 2, primeFactors := [2,1297]},
    .lucas {root := 10, primeFactors := [2,3]}])

theorem pr1211999 : Nat.Prime 1211999 := by
  primality (cert := .witnesses [.lucas {root := 29, primeFactors := [2,17,43,829]}])

theorem pr1218779 : Nat.Prime 1218779 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,55399]},
    .lucas {root := 6, primeFactors := [2,3,7,1319]},
    .lucas {root := 13, primeFactors := [2,659]}])

theorem pr1222831 : Nat.Prime 1222831 := by
  primality (cert := .witnesses [.lucas {root := 28, primeFactors := [2,3,5,7,647]}])

theorem pr1260359 : Nat.Prime 1260359 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,11,59,971]}])

theorem pr1290167 : Nat.Prime 1290167 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,645083]},
    .lucas {root := 2, primeFactors := [2,17,18973]},
    .lucas {root := 2, primeFactors := [2,3,17,31]}])

theorem pr1295051 : Nat.Prime 1295051 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,59,439]}])

theorem pr1370533 : Nat.Prime 1370533 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,181,631]}])

theorem pr1514549 : Nat.Prime 1514549 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,54091]},
    .lucas {root := 3, primeFactors := [2,3,5,601]}])

theorem pr1660199 : Nat.Prime 1660199 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,830099]},
    .lucas {root := 2, primeFactors := [2,113,3673]},
    .lucas {root := 5, primeFactors := [2,3,17]}])

theorem pr1702747 : Nat.Prime 1702747 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,94597]},
    .lucas {root := 5, primeFactors := [2,3,7883]},
    .lucas {root := 2, primeFactors := [2,7,563]}])

theorem pr1712197 : Nat.Prime 1712197 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,199,239]}])

theorem pr1741451 : Nat.Prime 1741451 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,29,1201]},
    .lucas {root := 11, primeFactors := [2,3,5]}])

theorem pr1790149 : Nat.Prime 1790149 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,241,619]}])

theorem pr1846153 : Nat.Prime 1846153 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,7,11,37]}])

theorem pr1883639 : Nat.Prime 1883639 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,67,14057]},
    .lucas {root := 3, primeFactors := [2,7,251]}])

theorem pr1949117 : Nat.Prime 1949117 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13,37483]},
    .lucas {root := 2, primeFactors := [2,3,6247]},
    .lucas {root := 5, primeFactors := [2,3,347]}])

theorem pr2060449 : Nat.Prime 2060449 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,13,127]}])

theorem pr2085197 : Nat.Prime 2085197 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,521299]},
    .lucas {root := 2, primeFactors := [2,3,28961]},
    .lucas {root := 3, primeFactors := [2,5,181]}])

theorem pr2087147 : Nat.Prime 2087147 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,41,25453]},
    .lucas {root := 2, primeFactors := [2,3,7,101]}])

theorem pr2185187 : Nat.Prime 2185187 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,1092593]},
    .lucas {root := 3, primeFactors := [2,23,2969]},
    .lucas {root := 3, primeFactors := [2,7,53]}])

theorem pr2198407 : Nat.Prime 2198407 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,17,3079]},
    .lucas {root := 6, primeFactors := [2,3,19]}])

theorem pr2240977 : Nat.Prime 2240977 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,46687]},
    .lucas {root := 3, primeFactors := [2,3,31,251]}])

theorem pr2544469 : Nat.Prime 2544469 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,212039]},
    .lucas {root := 7, primeFactors := [2,106019]},
    .lucas {root := 2, primeFactors := [2,11,61,79]}])

theorem pr2648047 : Nat.Prime 2648047 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,109,4049]},
    .lucas {root := 3, primeFactors := [2,11,23]}])

theorem pr2650807 : Nat.Prime 2650807 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,16363]},
    .lucas {root := 2, primeFactors := [2,3,101]}])

theorem pr2667979 : Nat.Prime 2667979 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,43,383]}])

theorem pr2681893 : Nat.Prime 2681893 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,23,41,79]}])

theorem pr2713673 : Nat.Prime 2713673 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,13,97,269]}])

theorem pr2888021 : Nat.Prime 2888021 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,197,733]}])

theorem pr2893679 : Nat.Prime 2893679 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,29,49891]},
    .lucas {root := 2, primeFactors := [2,3,5,1663]},
    .lucas {root := 3, primeFactors := [2,3,277]}])

theorem pr2973881 : Nat.Prime 2973881 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,7,13,19,43]}])

theorem pr3159469 : Nat.Prime 3159469 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,13,43,157]}])

theorem pr3311219 : Nat.Prime 3311219 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,23,71983]},
    .lucas {root := 3, primeFactors := [2,3,31,43]}])

theorem pr3399287 : Nat.Prime 3399287 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,11,17,61,149]}])

theorem pr3517279 : Nat.Prime 3517279 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,586213]},
    .lucas {root := 2, primeFactors := [2,3,11,4441]},
    .lucas {root := 21, primeFactors := [2,3,5,37]}])

theorem pr3682703 : Nat.Prime 3682703 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,41,97,463]}])

theorem pr3718901 : Nat.Prime 3718901 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,37189]},
    .lucas {root := 2, primeFactors := [2,3,1033]},
    .lucas {root := 5, primeFactors := [2,3,43]}])

theorem pr3889807 : Nat.Prime 3889807 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,23,71,397]}])

theorem pr3932723 : Nat.Prime 3932723 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,31,137,463]}])

theorem pr4007741 : Nat.Prime 4007741 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,11,18217]},
    .lucas {root := 7, primeFactors := [2,3,11,23]}])

theorem pr4050589 : Nat.Prime 4050589 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,227,1487]},
    .lucas {root := 5, primeFactors := [2,743]}])

theorem pr4080103 : Nat.Prime 4080103 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,13,17,181]}])

theorem pr4080137 : Nat.Prime 4080137 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,17,19,1579]},
    .lucas {root := 3, primeFactors := [2,3,263]}])

theorem pr4468741 : Nat.Prime 4468741 := by
  primality (cert := .witnesses [.lucas {root := 14, primeFactors := [2,3,5,71,1049]},
    .lucas {root := 3, primeFactors := [2,131]}])

theorem pr4657423 : Nat.Prime 4657423 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,11,17,593]}])

theorem pr4724233 : Nat.Prime 4724233 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,17,11579]},
    .lucas {root := 2, primeFactors := [2,7,827]}])

theorem pr4768913 : Nat.Prime 4768913 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,23,12959]},
    .lucas {root := 7, primeFactors := [2,11,19,31]}])

theorem pr4773529 : Nat.Prime 4773529 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,167,397]}])

theorem pr4814363 : Nat.Prime 4814363 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,31,11093]},
    .lucas {root := 2, primeFactors := [2,47,59]}])

theorem pr4861313 : Nat.Prime 4861313 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,163,233]}])

theorem pr4871641 : Nat.Prime 4871641 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,5,40597]},
    .lucas {root := 2, primeFactors := [2,3,17,199]}])

theorem pr5059799 : Nat.Prime 5059799 := by
  primality (cert := .witnesses [.lucas {root := 19, primeFactors := [2,2529899]},
    .lucas {root := 6, primeFactors := [2,7,157,1151]},
    .lucas {root := 17, primeFactors := [2,5,23]}])

theorem pr5107307 : Nat.Prime 5107307 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,29,173,509]}])

theorem pr5140381 : Nat.Prime 5140381 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,7,12239]},
    .lucas {root := 13, primeFactors := [2,29,211]}])

theorem pr5297639 : Nat.Prime 5297639 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,1453,1823]},
    .lucas {root := 2, primeFactors := [2,3,11]},
    .lucas {root := 5, primeFactors := [2,911]}])

theorem pr5333021 : Nat.Prime 5333021 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,7,11,3463]},
    .lucas {root := 3, primeFactors := [2,3,577]}])

theorem pr5511547 : Nat.Prime 5511547 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,127,2411]},
    .lucas {root := 6, primeFactors := [2,5,241]}])

theorem pr5892791 : Nat.Prime 5892791 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,5,31,19009]},
    .lucas {root := 23, primeFactors := [2,3,11]}])

theorem pr6016973 : Nat.Prime 6016973 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13,251,461]}])

theorem pr6667393 : Nat.Prime 6667393 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,97,179]}])

theorem pr6669197 : Nat.Prime 6669197 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,643,2593]},
    .lucas {root := 7, primeFactors := [2,3]}])

theorem pr7201697 : Nat.Prime 7201697 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,67,3359]},
    .lucas {root := 11, primeFactors := [2,23,73]}])

theorem pr7431961 : Nat.Prime 7431961 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,61933]},
    .lucas {root := 5, primeFactors := [2,3,13,397]}])

theorem pr9234971 : Nat.Prime 9234971 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,71,13007]},
    .lucas {root := 5, primeFactors := [2,7,929]}])

theorem pr9237121 : Nat.Prime 9237121 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,17,283]}])

theorem pr9252413 : Nat.Prime 9252413 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13,13687]},
    .lucas {root := 3, primeFactors := [2,3,2281]},
    .lucas {root := 7, primeFactors := [2,3,5,19]}])

theorem pr9257491 : Nat.Prime 9257491 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,11,1039]},
    .lucas {root := 3, primeFactors := [2,3,173]}])

theorem pr9319789 : Nat.Prime 9319789 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,29,79,113]}])

theorem pr9327863 : Nat.Prime 9327863 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,4663931]},
    .lucas {root := 2, primeFactors := [2,5,19,24547]},
    .lucas {root := 2, primeFactors := [2,3,4091]},
    .lucas {root := 2, primeFactors := [2,5,409]}])

theorem pr9429131 : Nat.Prime 9429131 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,19,49627]},
    .lucas {root := 3, primeFactors := [2,3,919]}])

theorem pr9444541 : Nat.Prime 9444541 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,7,113,199]}])

theorem pr20747780239 : Nat.Prime 20747780239 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,45139,76607]},
    .lucas {root := 2, primeFactors := [2,3,7523]},
    .lucas {root := 2, primeFactors := [2,3761]},
    .lucas {root := 3, primeFactors := [2,5,47]},
    .lucas {root := 5, primeFactors := [2,38303]},
    .lucas {root := 5, primeFactors := [2,11,1741]},
    .lucas {root := 2, primeFactors := [2,3,5,29]}])

theorem pr20747802769 : Nat.Prime 20747802769 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,7,11,5613583]},
    .lucas {root := 5, primeFactors := [2,3,13,79,911]}])

theorem pr20748092597 : Nat.Prime 20748092597 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,11,67363937]},
    .lucas {root := 3, primeFactors := [2,409,5147]},
    .lucas {root := 2, primeFactors := [2,31,83]}])

theorem pr20767135159 : Nat.Prime 20767135159 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,7,11,4994501]},
    .lucas {root := 2, primeFactors := [2,5,7,1427]},
    .lucas {root := 2, primeFactors := [2,23,31]}])

theorem pr20784175759 : Nat.Prime 20784175759 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,17,67922143]},
    .lucas {root := 3, primeFactors := [2,3,353,32069]},
    .lucas {root := 2, primeFactors := [2,8017]},
    .lucas {root := 5, primeFactors := [2,3,167]}])

theorem pr20789872567 : Nat.Prime 20789872567 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,829,4179709]},
    .lucas {root := 2, primeFactors := [2,3,13,229]}])

theorem pr20939604877 : Nat.Prime 20939604877 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,47,12375653]},
    .lucas {root := 2, primeFactors := [2,3093913]},
    .lucas {root := 5, primeFactors := [2,3,97,443]}])

theorem pr20969999537 : Nat.Prime 20969999537 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,643,2038297]},
    .lucas {root := 10, primeFactors := [2,3,13,47,139]}])

theorem pr20989482967 : Nat.Prime 20989482967 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,223,1743023]},
    .lucas {root := 5, primeFactors := [2,19,45869]},
    .lucas {root := 2, primeFactors := [2,11467]},
    .lucas {root := 5, primeFactors := [2,3,7,13]}])

theorem pr21131941619 : Nat.Prime 21131941619 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,29,59,6175319]},
    .lucas {root := 13, primeFactors := [2,17,29,6263]},
    .lucas {root := 5, primeFactors := [2,31,101]}])

theorem pr21285119329 : Nat.Prime 21285119329 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,11,29,695047]},
    .lucas {root := 3, primeFactors := [2,3,11,10531]},
    .lucas {root := 3, primeFactors := [2,3,5,13]}])

theorem pr21313035109 : Nat.Prime 21313035109 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,107,5532979]},
    .lucas {root := 3, primeFactors := [2,3,11,83833]},
    .lucas {root := 5, primeFactors := [2,3,7,499]}])

theorem pr21578559479 : Nat.Prime 21578559479 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,7,157,9817361]},
    .lucas {root := 3, primeFactors := [2,5,7,47,373]}])

theorem pr21636419359 : Nat.Prime 21636419359 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,401,8992693]},
    .lucas {root := 2, primeFactors := [2,3,249797]},
    .lucas {root := 2, primeFactors := [2,197,317]}])

theorem pr21643381979 : Nat.Prime 21643381979 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,10821690989]},
    .lucas {root := 2, primeFactors := [2,139,181,191,563]}])

theorem pr21707672627 : Nat.Prime 21707672627 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,89,121953217]},
    .lucas {root := 17, primeFactors := [2,3,7,11,73,113]}])

theorem pr21762596627 : Nat.Prime 21762596627 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,31,73,4808351]},
    .lucas {root := 11, primeFactors := [2,5,96167]},
    .lucas {root := 5, primeFactors := [2,7,6869]},
    .lucas {root := 2, primeFactors := [2,17,101]}])

theorem pr21762836089 : Nat.Prime 21762836089 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,7,1307,14159]},
    .lucas {root := 2, primeFactors := [2,653]},
    .lucas {root := 13, primeFactors := [2,7079]},
    .lucas {root := 7, primeFactors := [2,3539]},
    .lucas {root := 2, primeFactors := [2,29,61]}])

theorem pr21822068399 : Nat.Prime 21822068399 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,13,601,1396523]},
    .lucas {root := 2, primeFactors := [2,698261]},
    .lucas {root := 2, primeFactors := [2,5,34913]},
    .lucas {root := 3, primeFactors := [2,1091]},
    .lucas {root := 2, primeFactors := [2,5,109]}])

theorem pr21832685107 : Nat.Prime 21832685107 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,3638780851]},
    .lucas {root := 15, primeFactors := [2,3,5,24258539]},
    .lucas {root := 2, primeFactors := [2,1889,6421]},
    .lucas {root := 3, primeFactors := [2,59]},
    .lucas {root := 6, primeFactors := [2,3,5,107]}])

theorem pr21834290129 : Nat.Prime 21834290129 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,211,923929]},
    .lucas {root := 7, primeFactors := [2,3,137,281]}])

theorem pr21840636127 : Nat.Prime 21840636127 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,59509,61169]},
    .lucas {root := 10, primeFactors := [2,3,19,29]},
    .lucas {root := 3, primeFactors := [2,3823]},
    .lucas {root := 3, primeFactors := [2,3,7,13]}])

theorem pr21937416617 : Nat.Prime 21937416617 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,149,2591,7103]},
    .lucas {root := 7, primeFactors := [2,5,7,37]},
    .lucas {root := 5, primeFactors := [2,53,67]}])

theorem pr21939272629 : Nat.Prime 21939272629 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,13,20090909]},
    .lucas {root := 2, primeFactors := [2,191,26297]},
    .lucas {root := 3, primeFactors := [2,19,173]}])

theorem pr21939366629 : Nat.Prime 21939366629 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,61,89915437]},
    .lucas {root := 2, primeFactors := [2,3,13,14779]},
    .lucas {root := 3, primeFactors := [2,3,821]}])

theorem pr22079559847 : Nat.Prime 22079559847 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,17,31,6982783]},
    .lucas {root := 5, primeFactors := [2,3,103,11299]},
    .lucas {root := 3, primeFactors := [2,3,7,269]}])

theorem pr22110811249 : Nat.Prime 22110811249 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,113,4076477]},
    .lucas {root := 2, primeFactors := [2,1019119]},
    .lucas {root := 6, primeFactors := [2,3,29,5857]},
    .lucas {root := 7, primeFactors := [2,3,61]}])

theorem pr22124137709 : Nat.Prime 22124137709 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,83,66638969]},
    .lucas {root := 3, primeFactors := [2,11,593,1277]},
    .lucas {root := 2, primeFactors := [2,11,29]}])

theorem pr22179984899 : Nat.Prime 22179984899 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,17,443,1472579]},
    .lucas {root := 2, primeFactors := [2,43,17123]},
    .lucas {root := 2, primeFactors := [2,7,1223]},
    .lucas {root := 5, primeFactors := [2,13,47]}])

theorem pr22202192297 : Nat.Prime 22202192297 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,59,47038543]},
    .lucas {root := 3, primeFactors := [2,3,23,340859]},
    .lucas {root := 2, primeFactors := [2,7,97,251]}])

theorem pr22253511557 : Nat.Prime 22253511557 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5563377889]},
    .lucas {root := 7, primeFactors := [2,3,73,661,1201]},
    .lucas {root := 11, primeFactors := [2,3,5]}])

theorem pr22312737757 : Nat.Prime 22312737757 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,41,53,285227]},
    .lucas {root := 2, primeFactors := [2,17,8389]},
    .lucas {root := 6, primeFactors := [2,3,233]}])

theorem pr22351141409 : Nat.Prime 22351141409 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,17,41086657]},
    .lucas {root := 5, primeFactors := [2,3,13,31,59]}])

theorem pr22360487329 : Nat.Prime 22360487329 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,17,281,16253]},
    .lucas {root := 2, primeFactors := [2,17,239]}])

theorem pr22451281547 : Nat.Prime 22451281547 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,73,153775901]},
    .lucas {root := 2, primeFactors := [2,5,641,2399]},
    .lucas {root := 11, primeFactors := [2,11,109]}])

theorem pr22622065769 : Nat.Prime 22622065769 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,193,3673,3989]},
    .lucas {root := 5, primeFactors := [2,3,17]},
    .lucas {root := 2, primeFactors := [2,997]}])

theorem pr22642608179 : Nat.Prime 22642608179 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,61,185595149]},
    .lucas {root := 2, primeFactors := [2,46398787]},
    .lucas {root := 3, primeFactors := [2,3,7,97,1627]},
    .lucas {root := 3, primeFactors := [2,3,271]}])

theorem pr22689568927 : Nat.Prime 22689568927 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,1260531607]},
    .lucas {root := 5, primeFactors := [2,3,17,23,571,941]}])

theorem pr22755698659 : Nat.Prime 22755698659 := by
  primality (cert := .witnesses [.lucas {root := 12, primeFactors := [2,3,7,11,71,77081]},
    .lucas {root := 3, primeFactors := [2,5,41,47]}])

theorem pr22776670247 : Nat.Prime 22776670247 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,11,281,3684353]},
    .lucas {root := 3, primeFactors := [2,7,257]}])

theorem pr22851161519 : Nat.Prime 22851161519 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,59611,191669]},
    .lucas {root := 2, primeFactors := [2,3,5,1987]},
    .lucas {root := 2, primeFactors := [2,3,331]},
    .lucas {root := 2, primeFactors := [2,47917]},
    .lucas {root := 5, primeFactors := [2,3,11]}])

theorem pr22908162197 : Nat.Prime 22908162197 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,23,249001763]},
    .lucas {root := 2, primeFactors := [2,9029,13789]},
    .lucas {root := 2, primeFactors := [2,37,61]},
    .lucas {root := 7, primeFactors := [2,3,383]}])

theorem pr22987698319 : Nat.Prime 22987698319 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,13,1283,25523]},
    .lucas {root := 2, primeFactors := [2,641]},
    .lucas {root := 2, primeFactors := [2,7,1823]},
    .lucas {root := 5, primeFactors := [2,911]}])

theorem pr22993920889 : Nat.Prime 22993920889 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,3,958080037]},
    .lucas {root := 5, primeFactors := [2,3,79840003]},
    .lucas {root := 3, primeFactors := [2,3,11,1209697]},
    .lucas {root := 5, primeFactors := [2,3,12601]},
    .lucas {root := 11, primeFactors := [2,3,5,7]}])

theorem pr23021644157 : Nat.Prime 23021644157 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,41,4391,4567]},
    .lucas {root := 14, primeFactors := [2,5,439]},
    .lucas {root := 3, primeFactors := [2,3,761]}])

theorem pr23054215087 : Nat.Prime 23054215087 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,29,2103103]},
    .lucas {root := 5, primeFactors := [2,3,31,3769]},
    .lucas {root := 7, primeFactors := [2,3,157]}])

theorem pr23104529869 : Nat.Prime 23104529869 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,7,7481,36767]},
    .lucas {root := 6, primeFactors := [2,5,11,17]},
    .lucas {root := 5, primeFactors := [2,31,593]}])

theorem pr23181155737 : Nat.Prime 23181155737 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,89,10852601]},
    .lucas {root := 3, primeFactors := [2,5,11,4933]},
    .lucas {root := 2, primeFactors := [2,3,137]}])

theorem pr23225733757 : Nat.Prime 23225733757 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,47,541,25373]},
    .lucas {root := 2, primeFactors := [2,6343]},
    .lucas {root := 3, primeFactors := [2,3,7,151]}])

theorem pr23235894767 : Nat.Prime 23235894767 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,7,237100967]},
    .lucas {root := 5, primeFactors := [2,1283,92401]},
    .lucas {root := 2, primeFactors := [2,641]},
    .lucas {root := 34, primeFactors := [2,3,5,7,11]}])

theorem pr23258720717 : Nat.Prime 23258720717 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,11,75515327]},
    .lucas {root := 5, primeFactors := [2,17,199,11161]},
    .lucas {root := 7, primeFactors := [2,3,5,31]}])

theorem pr23303816099 : Nat.Prime 23303816099 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11651908049]},
    .lucas {root := 3, primeFactors := [2,11,3631,18233]},
    .lucas {root := 15, primeFactors := [2,3,5,11]},
    .lucas {root := 3, primeFactors := [2,43,53]}])

theorem pr23327344637 : Nat.Prime 23327344637 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5831836159]},
    .lucas {root := 3, primeFactors := [2,3,5527,175859]},
    .lucas {root := 5, primeFactors := [2,3,307]},
    .lucas {root := 2, primeFactors := [2,23,3823]},
    .lucas {root := 3, primeFactors := [2,3,7,13]}])

theorem pr23329505729 : Nat.Prime 23329505729 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,23,283,56003]},
    .lucas {root := 2, primeFactors := [2,28001]},
    .lucas {root := 3, primeFactors := [2,5,7]}])

end DC1429
