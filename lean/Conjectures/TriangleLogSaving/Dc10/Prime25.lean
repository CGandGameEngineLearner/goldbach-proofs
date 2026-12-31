import Mathlib
namespace DC1429

theorem pr51949061599 : Nat.Prime 51949061599 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,1236882419]},
    .lucas {root := 2, primeFactors := [2,379,1631771]},
    .lucas {root := 2, primeFactors := [2,5,7,23311]},
    .lucas {root := 3, primeFactors := [2,3,5,7,37]}])

theorem pr51950071609 : Nat.Prime 51950071609 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,677,3197321]},
    .lucas {root := 3, primeFactors := [2,5,7,19,601]}])

theorem pr51950230681 : Nat.Prime 51950230681 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,432918589]},
    .lucas {root := 2, primeFactors := [2,3,347,103967]},
    .lucas {root := 5, primeFactors := [2,227,229]}])

theorem pr51959039749 : Nat.Prime 51959039749 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,11,47,739,1619]},
    .lucas {root := 2, primeFactors := [2,809]}])

theorem pr51962745911 : Nat.Prime 51962745911 := by
  primality (cert := .witnesses [.lucas {root := 29, primeFactors := [2,5,31,167621761]},
    .lucas {root := 7, primeFactors := [2,3,5,29101]},
    .lucas {root := 2, primeFactors := [2,3,5,97]}])

theorem pr51965460419 : Nat.Prime 51965460419 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,47,552824047]},
    .lucas {root := 3, primeFactors := [2,3,373,82339]},
    .lucas {root := 2, primeFactors := [2,3,13723]},
    .lucas {root := 2, primeFactors := [2,3,2287]},
    .lucas {root := 19, primeFactors := [2,3,127]}])

theorem pr51966651389 : Nat.Prime 51966651389 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,103,126132649]},
    .lucas {root := 7, primeFactors := [2,3,5255527]},
    .lucas {root := 5, primeFactors := [2,3,383,2287]},
    .lucas {root := 19, primeFactors := [2,3,127]}])

theorem pr51974435879 : Nat.Prime 51974435879 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,59,440461321]},
    .lucas {root := 7, primeFactors := [2,3,5,13,37,587]}])

theorem pr51975243391 : Nat.Prime 51975243391 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,7,247501159]},
    .lucas {root := 6, primeFactors := [2,3,41250193]},
    .lucas {root := 5, primeFactors := [2,3,179,4801]},
    .lucas {root := 7, primeFactors := [2,3,5]}])

theorem pr51977617421 : Nat.Prime 51977617421 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,769,3379559]},
    .lucas {root := 7, primeFactors := [2,7,13,31,599]}])

theorem pr51987084491 : Nat.Prime 51987084491 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,11,137,3449707]},
    .lucas {root := 3, primeFactors := [2,3,13,47,941]}])

theorem pr51988566211 : Nat.Prime 51988566211 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,7,41,6038161]},
    .lucas {root := 7, primeFactors := [2,3,5,139,181]}])

theorem pr51995702701 : Nat.Prime 51995702701 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,73,791411]},
    .lucas {root := 2, primeFactors := [2,5,29,2729]},
    .lucas {root := 3, primeFactors := [2,11,31]}])

theorem pr51997295789 : Nat.Prime 51997295789 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,659,967,20399]},
    .lucas {root := 7, primeFactors := [2,7,31,47]}])

theorem pr52008606491 : Nat.Prime 52008606491 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,51581,100829]},
    .lucas {root := 2, primeFactors := [2,5,2579]},
    .lucas {root := 2, primeFactors := [2,1289]},
    .lucas {root := 6, primeFactors := [2,7,23]},
    .lucas {root := 2, primeFactors := [2,7,13,277]}])

theorem pr52012236061 : Nat.Prime 52012236061 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,283,811,1259]},
    .lucas {root := 2, primeFactors := [2,17,37]}])

theorem pr52019468531 : Nat.Prime 52019468531 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,5201946853]},
    .lucas {root := 2, primeFactors := [2,3,239,1813789]},
    .lucas {root := 2, primeFactors := [2,3,50383]},
    .lucas {root := 3, primeFactors := [2,3,311]}])

theorem pr52023776621 : Nat.Prime 52023776621 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,317,8205643]},
    .lucas {root := 2, primeFactors := [2,3,151,3019]},
    .lucas {root := 2, primeFactors := [2,3,503]}])

theorem pr52027762729 : Nat.Prime 52027762729 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,2167823447]},
    .lucas {root := 5, primeFactors := [2,6091,177953]},
    .lucas {root := 7, primeFactors := [2,3,5,7,29]},
    .lucas {root := 3, primeFactors := [2,67,83]}])

theorem pr52029133459 : Nat.Prime 52029133459 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,8671522243]},
    .lucas {root := 3, primeFactors := [2,3,37,367,106433]},
    .lucas {root := 3, primeFactors := [2,1663]},
    .lucas {root := 3, primeFactors := [2,3,277]}])

theorem pr52033913861 : Nat.Prime 52033913861 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,43,67,283,3191]},
    .lucas {root := 11, primeFactors := [2,5,11,29]}])

theorem pr52036032319 : Nat.Prime 52036032319 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,29,367,28099]},
    .lucas {root := 2, primeFactors := [2,3,7,223]}])

theorem pr52044017369 : Nat.Prime 52044017369 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,37,25117769]},
    .lucas {root := 3, primeFactors := [2,13,241517]},
    .lucas {root := 2, primeFactors := [2,11,499]}])

theorem pr52049232899 : Nat.Prime 52049232899 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13,23,87038851]},
    .lucas {root := 2, primeFactors := [2,3,5,580259]},
    .lucas {root := 2, primeFactors := [2,7,31,191]}])

theorem pr52054936429 : Nat.Prime 52054936429 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,11,17,23197387]},
    .lucas {root := 2, primeFactors := [2,3,23,107,1571]},
    .lucas {root := 2, primeFactors := [2,5,157]}])

theorem pr52057967669 : Nat.Prime 52057967669 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,13513,137587]},
    .lucas {root := 5, primeFactors := [2,3,563]},
    .lucas {root := 3, primeFactors := [2,3,23,997]}])

theorem pr52062995069 : Nat.Prime 52062995069 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,29,41,1563829]},
    .lucas {root := 2, primeFactors := [2,3,7,18617]},
    .lucas {root := 3, primeFactors := [2,13,179]}])

theorem pr52068711199 : Nat.Prime 52068711199 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,163,7605713]},
    .lucas {root := 3, primeFactors := [2,53,8969]},
    .lucas {root := 3, primeFactors := [2,19,59]}])

theorem pr52068995851 : Nat.Prime 52068995851 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,347126639]},
    .lucas {root := 13, primeFactors := [2,17,947,10781]},
    .lucas {root := 10, primeFactors := [2,5,7,11]}])

theorem pr52073390711 : Nat.Prime 52073390711 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,5,11,17,27846733]},
    .lucas {root := 2, primeFactors := [2,3,607,3823]},
    .lucas {root := 3, primeFactors := [2,3,7,13]}])

theorem pr52083595061 : Nat.Prime 52083595061 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,7,372025679]},
    .lucas {root := 7, primeFactors := [2,186012839]},
    .lucas {root := 31, primeFactors := [2,11,37,228517]},
    .lucas {root := 2, primeFactors := [2,3,137,139]}])

theorem pr52083914741 : Nat.Prime 52083914741 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,11,13,29,79,7949]},
    .lucas {root := 2, primeFactors := [2,1987]},
    .lucas {root := 2, primeFactors := [2,3,331]}])

theorem pr52085752969 : Nat.Prime 52085752969 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,53,40947919]},
    .lucas {root := 6, primeFactors := [2,3,11,379,1637]},
    .lucas {root := 2, primeFactors := [2,409]}])

theorem pr52087119541 : Nat.Prime 52087119541 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,868118659]},
    .lucas {root := 3, primeFactors := [2,3,11,43,113,2707]},
    .lucas {root := 2, primeFactors := [2,3,11,41]}])

theorem pr52090473091 : Nat.Prime 52090473091 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,5,29,191,313477]},
    .lucas {root := 2, primeFactors := [2,3,151,173]}])

theorem pr52091865029 : Nat.Prime 52091865029 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,37,113,444971]},
    .lucas {root := 2, primeFactors := [2,5,44497]},
    .lucas {root := 5, primeFactors := [2,3,103]}])

theorem pr52092469301 : Nat.Prime 52092469301 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,17,30642629]},
    .lucas {root := 2, primeFactors := [2,977,7841]},
    .lucas {root := 12, primeFactors := [2,5,7]}])

theorem pr52096527181 : Nat.Prime 52096527181 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,289425151]},
    .lucas {root := 6, primeFactors := [2,3,5,7,41,83]}])

theorem pr52098806821 : Nat.Prime 52098806821 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,29,37,809239]},
    .lucas {root := 3, primeFactors := [2,3,134873]},
    .lucas {root := 3, primeFactors := [2,23,733]}])

theorem pr52103526589 : Nat.Prime 52103526589 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,659,732079]},
    .lucas {root := 6, primeFactors := [2,3,4519]},
    .lucas {root := 3, primeFactors := [2,3,251]}])

theorem pr52104962071 : Nat.Prime 52104962071 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,7,29,950647]},
    .lucas {root := 3, primeFactors := [2,3,19,31,269]}])

theorem pr52108664789 : Nat.Prime 52108664789 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13027166197]},
    .lucas {root := 2, primeFactors := [2,3,11,98690653]},
    .lucas {root := 2, primeFactors := [2,3,83,33029]},
    .lucas {root := 2, primeFactors := [2,23,359]}])

theorem pr52109147809 : Nat.Prime 52109147809 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,6977,25933]},
    .lucas {root := 3, primeFactors := [2,109]},
    .lucas {root := 2, primeFactors := [2,3,2161]},
    .lucas {root := 23, primeFactors := [2,3,5]}])

theorem pr52111399061 : Nat.Prime 52111399061 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,7,1933,27509]},
    .lucas {root := 5, primeFactors := [2,3,7,23]},
    .lucas {root := 2, primeFactors := [2,13,23]}])

theorem pr52121970619 : Nat.Prime 52121970619 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,157,55331179]},
    .lucas {root := 2, primeFactors := [2,3,7,1317409]},
    .lucas {root := 17, primeFactors := [2,3,13723]},
    .lucas {root := 2, primeFactors := [2,3,2287]},
    .lucas {root := 19, primeFactors := [2,3,127]}])

theorem pr52126985441 : Nat.Prime 52126985441 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,325793659]},
    .lucas {root := 2, primeFactors := [2,3,37,1467539]},
    .lucas {root := 2, primeFactors := [2,23,61,523]}])

theorem pr52139919959 : Nat.Prime 52139919959 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,7,631,5902187]},
    .lucas {root := 2, primeFactors := [2,53,55681]},
    .lucas {root := 11, primeFactors := [2,3,5,29]}])

theorem pr52139977931 : Nat.Prime 52139977931 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,46133,113021]},
    .lucas {root := 2, primeFactors := [2,19,607]},
    .lucas {root := 2, primeFactors := [2,5,5651]},
    .lucas {root := 2, primeFactors := [2,5,113]}])

theorem pr52143036329 : Nat.Prime 52143036329 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,23,7109,39863]},
    .lucas {root := 2, primeFactors := [2,1777]},
    .lucas {root := 5, primeFactors := [2,3,37]},
    .lucas {root := 5, primeFactors := [2,19,1049]},
    .lucas {root := 3, primeFactors := [2,131]}])

theorem pr52143176521 : Nat.Prime 52143176521 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,5,113,142421]},
    .lucas {root := 2, primeFactors := [2,5,7121]},
    .lucas {root := 3, primeFactors := [2,5,89]}])

theorem pr52149320659 : Nat.Prime 52149320659 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,47,307,200789]},
    .lucas {root := 2, primeFactors := [2,7,71,101]}])

theorem pr52151909549 : Nat.Prime 52151909549 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,457,4157,6863]},
    .lucas {root := 2, primeFactors := [2,1039]},
    .lucas {root := 3, primeFactors := [2,3,173]},
    .lucas {root := 5, primeFactors := [2,47,73]}])

theorem pr52152866879 : Nat.Prime 52152866879 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,7,532172111]},
    .lucas {root := 11, primeFactors := [2,5,37,1438303]},
    .lucas {root := 5, primeFactors := [2,3,17,59,239]}])

theorem pr52158656509 : Nat.Prime 52158656509 := by
  primality (cert := .witnesses [.lucas {root := 14, primeFactors := [2,3,7,620936387]},
    .lucas {root := 2, primeFactors := [2,7,31,1430729]},
    .lucas {root := 3, primeFactors := [2,13,13757]},
    .lucas {root := 2, primeFactors := [2,19,181]}])

theorem pr52160128729 : Nat.Prime 52160128729 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,67,32437891]},
    .lucas {root := 3, primeFactors := [2,3,5,360421]},
    .lucas {root := 2, primeFactors := [2,3,5,6007]},
    .lucas {root := 3, primeFactors := [2,3,7,11,13]}])

theorem pr52162578599 : Nat.Prime 52162578599 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,13,347,5781709]},
    .lucas {root := 2, primeFactors := [2,3,160603]},
    .lucas {root := 2, primeFactors := [2,3,13,29,71]}])

theorem pr52164324491 : Nat.Prime 52164324491 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,29,139,229,5651]},
    .lucas {root := 2, primeFactors := [2,5,113]}])

theorem pr52171235551 : Nat.Prime 52171235551 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,7,103,113,1423]},
    .lucas {root := 3, primeFactors := [2,3,79]}])

theorem pr52172646049 : Nat.Prime 52172646049 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,461,130987]},
    .lucas {root := 5, primeFactors := [2,3,19,383]}])

theorem pr52175730571 : Nat.Prime 52175730571 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,317,5486407]},
    .lucas {root := 6, primeFactors := [2,3,109,8389]},
    .lucas {root := 6, primeFactors := [2,3,233]}])

theorem pr52181059331 : Nat.Prime 52181059331 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,23,401,565771]},
    .lucas {root := 12, primeFactors := [2,3,5,18859]},
    .lucas {root := 2, primeFactors := [2,3,7,449]}])

theorem pr52184022659 : Nat.Prime 52184022659 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,131,373,523,1021]}])

theorem pr52188352901 : Nat.Prime 52188352901 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,1699,307171]},
    .lucas {root := 3, primeFactors := [2,3,283]},
    .lucas {root := 2, primeFactors := [2,3,5,3413]},
    .lucas {root := 2, primeFactors := [2,853]}])

theorem pr52194844969 : Nat.Prime 52194844969 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,7,310683601]},
    .lucas {root := 11, primeFactors := [2,3,5,43,223]}])

theorem pr52195918301 : Nat.Prime 52195918301 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,31,197,85469]},
    .lucas {root := 3, primeFactors := [2,23,929]}])

theorem pr52201715369 : Nat.Prime 52201715369 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,11,827,717293]},
    .lucas {root := 2, primeFactors := [2,103,1741]},
    .lucas {root := 2, primeFactors := [2,3,5,29]}])

theorem pr52206053311 : Nat.Prime 52206053311 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,193355753]},
    .lucas {root := 3, primeFactors := [2,24169469]},
    .lucas {root := 2, primeFactors := [2,47,59,2179]},
    .lucas {root := 7, primeFactors := [2,3,11]}])

theorem pr52208212079 : Nat.Prime 52208212079 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,11,239,9929291]},
    .lucas {root := 10, primeFactors := [2,5,7,83,1709]},
    .lucas {root := 3, primeFactors := [2,7,61]}])

theorem pr52208465539 : Nat.Prime 52208465539 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,1069,8139767]},
    .lucas {root := 6, primeFactors := [2,3,89]},
    .lucas {root := 5, primeFactors := [2,227,17929]},
    .lucas {root := 11, primeFactors := [2,3,83]}])

theorem pr52208522521 : Nat.Prime 52208522521 := by
  primality (cert := .witnesses [.lucas {root := 31, primeFactors := [2,3,5,7,11,17,29,73,157]}])

theorem pr52209768011 : Nat.Prime 52209768011 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,5220976801]},
    .lucas {root := 11, primeFactors := [2,3,5,13,167339]},
    .lucas {root := 2, primeFactors := [2,31,2699]},
    .lucas {root := 2, primeFactors := [2,19,71]}])

theorem pr52213133569 : Nat.Prime 52213133569 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,3,67985851]},
    .lucas {root := 2, primeFactors := [2,3,5,453239]},
    .lucas {root := 13, primeFactors := [2,23,59,167]}])

theorem pr52216382321 : Nat.Prime 52216382321 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,83,1321,5953]},
    .lucas {root := 13, primeFactors := [2,3,5,11]},
    .lucas {root := 7, primeFactors := [2,3,31]}])

theorem pr52217654449 : Nat.Prime 52217654449 := by
  primality (cert := .witnesses [.lucas {root := 31, primeFactors := [2,3,41,26533361]},
    .lucas {root := 3, primeFactors := [2,5,7,47381]},
    .lucas {root := 2, primeFactors := [2,5,23,103]}])

theorem pr52220974471 : Nat.Prime 52220974471 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,7,211,1178537]},
    .lucas {root := 3, primeFactors := [2,179,823]}])

theorem pr52221200201 : Nat.Prime 52221200201 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,13,107,187711]},
    .lucas {root := 21, primeFactors := [2,3,5,6257]},
    .lucas {root := 3, primeFactors := [2,17,23]}])

theorem pr52221587851 : Nat.Prime 52221587851 := by
  primality (cert := .witnesses [.lucas {root := 14, primeFactors := [2,3,5,31,3743483]},
    .lucas {root := 2, primeFactors := [2,281,6661]},
    .lucas {root := 6, primeFactors := [2,3,5,37]}])

theorem pr52224253979 : Nat.Prime 52224253979 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13,1597,1257749]},
    .lucas {root := 11, primeFactors := [2,3,7,19]},
    .lucas {root := 2, primeFactors := [2,89,3533]},
    .lucas {root := 2, primeFactors := [2,883]}])

theorem pr52224514249 : Nat.Prime 52224514249 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,2176021427]},
    .lucas {root := 2, primeFactors := [2,1088010713]},
    .lucas {root := 3, primeFactors := [2,53,2566063]},
    .lucas {root := 3, primeFactors := [2,3,142559]},
    .lucas {root := 7, primeFactors := [2,13,5483]},
    .lucas {root := 2, primeFactors := [2,2741]},
    .lucas {root := 2, primeFactors := [2,5,137]}])

theorem pr52228771321 : Nat.Prime 52228771321 := by
  primality (cert := .witnesses [.lucas {root := 14, primeFactors := [2,3,5,11,39567251]},
    .lucas {root := 2, primeFactors := [2,5,158269]},
    .lucas {root := 2, primeFactors := [2,3,11,109]}])

theorem pr52231309919 : Nat.Prime 52231309919 := by
  primality (cert := .witnesses [.lucas {root := 29, primeFactors := [2,43,607340813]},
    .lucas {root := 2, primeFactors := [2,13,11679631]},
    .lucas {root := 6, primeFactors := [2,3,5,23,16927]},
    .lucas {root := 6, primeFactors := [2,3,7,13,31]}])

theorem pr52235150899 : Nat.Prime 52235150899 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,383,3247243]},
    .lucas {root := 2, primeFactors := [2,3,59,9173]},
    .lucas {root := 2, primeFactors := [2,2293]},
    .lucas {root := 2, primeFactors := [2,3,191]}])

theorem pr52237264991 : Nat.Prime 52237264991 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,5,47,111143117]},
    .lucas {root := 2, primeFactors := [2,7,37,71,1511]},
    .lucas {root := 11, primeFactors := [2,5,151]}])

theorem pr52249918351 : Nat.Prime 52249918351 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,7,49761827]},
    .lucas {root := 2, primeFactors := [2,24880913]},
    .lucas {root := 3, primeFactors := [2,7,222151]},
    .lucas {root := 3, primeFactors := [2,3,5,1481]},
    .lucas {root := 3, primeFactors := [2,5,37]}])

theorem pr52250257009 : Nat.Prime 52250257009 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,43,977,2879]},
    .lucas {root := 7, primeFactors := [2,1439]},
    .lucas {root := 7, primeFactors := [2,719]}])

theorem pr52253788271 : Nat.Prime 52253788271 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,5,50539,103393]},
    .lucas {root := 2, primeFactors := [2,3,8423]},
    .lucas {root := 5, primeFactors := [2,4211]},
    .lucas {root := 6, primeFactors := [2,5,421]},
    .lucas {root := 5, primeFactors := [2,3,359]}])

theorem pr52254265181 : Nat.Prime 52254265181 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,13,83,2421421]},
    .lucas {root := 2, primeFactors := [2,3,5,40357]},
    .lucas {root := 5, primeFactors := [2,3,19,59]}])

theorem pr52267807621 : Nat.Prime 52267807621 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,7,41482387]},
    .lucas {root := 2, primeFactors := [2,3,11,23,9109]},
    .lucas {root := 10, primeFactors := [2,3,11,23]}])

theorem pr52269940049 : Nat.Prime 52269940049 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,47,73,952163]},
    .lucas {root := 2, primeFactors := [2,476081]},
    .lucas {root := 6, primeFactors := [2,5,11,541]}])

theorem pr52270418839 : Nat.Prime 52270418839 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,11,23,34433741]},
    .lucas {root := 2, primeFactors := [2,5,11,281,557]}])

theorem pr52270597409 : Nat.Prime 52270597409 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,17,96085657]},
    .lucas {root := 5, primeFactors := [2,3,444841]},
    .lucas {root := 7, primeFactors := [2,3,5,11,337]}])

theorem pr52275363559 : Nat.Prime 52275363559 := by
  primality (cert := .witnesses [.lucas {root := 15, primeFactors := [2,3,11,193,349,1069]},
    .lucas {root := 6, primeFactors := [2,3,89]}])

theorem pr52275829079 : Nat.Prime 52275829079 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,11,83,28628603]},
    .lucas {root := 2, primeFactors := [2,37,263,1471]},
    .lucas {root := 6, primeFactors := [2,3,5,7]}])

theorem pr52278521741 : Nat.Prime 52278521741 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,37,2381,29671]},
    .lucas {root := 3, primeFactors := [2,5,7,17]},
    .lucas {root := 6, primeFactors := [2,3,5,23,43]}])

theorem pr52280552479 : Nat.Prime 52280552479 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,7,11,2423,46703]},
    .lucas {root := 5, primeFactors := [2,7,173]},
    .lucas {root := 5, primeFactors := [2,19,1229]},
    .lucas {root := 2, primeFactors := [2,307]}])

theorem pr52281893029 : Nat.Prime 52281893029 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,6037,721687]},
    .lucas {root := 5, primeFactors := [2,3,503]},
    .lucas {root := 7, primeFactors := [2,3,7,17183]},
    .lucas {root := 5, primeFactors := [2,11,71]}])

theorem pr52284934829 : Nat.Prime 52284934829 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,23,81187787]},
    .lucas {root := 2, primeFactors := [2,67,605879]},
    .lucas {root := 7, primeFactors := [2,7,13,3329]},
    .lucas {root := 3, primeFactors := [2,13]}])

theorem pr52286330599 : Nat.Prime 52286330599 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,3,67,130065499]},
    .lucas {root := 3, primeFactors := [2,3,53,136337]},
    .lucas {root := 3, primeFactors := [2,8521]},
    .lucas {root := 13, primeFactors := [2,3,5,71]}])

theorem pr52287499091 : Nat.Prime 52287499091 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,29,1399,128879]},
    .lucas {root := 13, primeFactors := [2,3,233]},
    .lucas {root := 7, primeFactors := [2,64439]},
    .lucas {root := 7, primeFactors := [2,11,29,101]}])

theorem pr52288163341 : Nat.Prime 52288163341 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,7,397,557,563]}])

theorem pr52293877211 : Nat.Prime 52293877211 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,67,78050563]},
    .lucas {root := 2, primeFactors := [2,3,13008427]},
    .lucas {root := 2, primeFactors := [2,3,19,53,2153]},
    .lucas {root := 3, primeFactors := [2,269]}])

theorem pr52295885671 : Nat.Prime 52295885671 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,7,71,1093,3209]},
    .lucas {root := 5, primeFactors := [2,3,7,13]},
    .lucas {root := 3, primeFactors := [2,401]}])

theorem pr52296645749 : Nat.Prime 52296645749 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,29,191,541,4363]},
    .lucas {root := 2, primeFactors := [2,3,727]}])

theorem pr52301034451 : Nat.Prime 52301034451 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,7,179,631]}])

theorem pr52305461521 : Nat.Prime 52305461521 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,13,47,356693]},
    .lucas {root := 2, primeFactors := [2,7,12739]},
    .lucas {root := 2, primeFactors := [2,3,11,193]}])

theorem pr52309378081 : Nat.Prime 52309378081 := by
  primality (cert := .witnesses [.lucas {root := 19, primeFactors := [2,3,5,17,1117,1913]},
    .lucas {root := 2, primeFactors := [2,3,31]},
    .lucas {root := 3, primeFactors := [2,239]}])

theorem pr52309913371 : Nat.Prime 52309913371 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,11,13,12193453]},
    .lucas {root := 2, primeFactors := [2,3,338707]},
    .lucas {root := 3, primeFactors := [2,3,31,607]}])

theorem pr52311751511 : Nat.Prime 52311751511 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,5,48337,108223]},
    .lucas {root := 10, primeFactors := [2,3,19,53]},
    .lucas {root := 3, primeFactors := [2,3,17,1061]},
    .lucas {root := 2, primeFactors := [2,5,53]}])

theorem pr52322140921 : Nat.Prime 52322140921 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,5,7,83,139,5399]},
    .lucas {root := 7, primeFactors := [2,2699]},
    .lucas {root := 2, primeFactors := [2,19,71]}])

theorem pr52324689979 : Nat.Prime 52324689979 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,11,264266111]},
    .lucas {root := 7, primeFactors := [2,5,26426611]},
    .lucas {root := 3, primeFactors := [2,3,5,7,41947]},
    .lucas {root := 5, primeFactors := [2,3,6991]},
    .lucas {root := 6, primeFactors := [2,3,5,233]}])

theorem pr52324911689 : Nat.Prime 52324911689 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,7,934373423]},
    .lucas {root := 5, primeFactors := [2,101,4625611]},
    .lucas {root := 10, primeFactors := [2,3,5,11,107,131]}])

theorem pr52327438169 : Nat.Prime 52327438169 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,1549,4222679]},
    .lucas {root := 2, primeFactors := [2,3,43]},
    .lucas {root := 13, primeFactors := [2,163,12953]},
    .lucas {root := 3, primeFactors := [2,1619]},
    .lucas {root := 2, primeFactors := [2,809]}])

theorem pr52331384519 : Nat.Prime 52331384519 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,7,31,853,141359]},
    .lucas {root := 7, primeFactors := [2,7,23,439]}])

theorem pr52338337151 : Nat.Prime 52338337151 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,5,11,8467,11239]},
    .lucas {root := 2, primeFactors := [2,3,17,83]},
    .lucas {root := 3, primeFactors := [2,3,1873]},
    .lucas {root := 10, primeFactors := [2,3,13]}])

theorem pr52339962271 : Nat.Prime 52339962271 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,17,1153,89009]},
    .lucas {root := 5, primeFactors := [2,3]},
    .lucas {root := 3, primeFactors := [2,5563]},
    .lucas {root := 2, primeFactors := [2,3,103]}])

theorem pr52340354359 : Nat.Prime 52340354359 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,17,2609,196681]},
    .lucas {root := 3, primeFactors := [2,163]},
    .lucas {root := 19, primeFactors := [2,3,5,11,149]}])

theorem pr52343834129 : Nat.Prime 52343834129 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3271489633]},
    .lucas {root := 5, primeFactors := [2,3,11359339]},
    .lucas {root := 2, primeFactors := [2,3,1893223]},
    .lucas {root := 5, primeFactors := [2,3,17,23,269]}])

theorem pr52350905041 : Nat.Prime 52350905041 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,5,7,2213,14081]},
    .lucas {root := 2, primeFactors := [2,7,79]},
    .lucas {root := 3, primeFactors := [2,5,11]}])

theorem pr52351048129 : Nat.Prime 52351048129 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,31,1783,4933]},
    .lucas {root := 10, primeFactors := [2,3,11]},
    .lucas {root := 2, primeFactors := [2,3,137]}])

theorem pr52359295949 : Nat.Prime 52359295949 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13089823987]},
    .lucas {root := 3, primeFactors := [2,3,23,89,1065773]},
    .lucas {root := 3, primeFactors := [2,47,5669]},
    .lucas {root := 3, primeFactors := [2,13,109]}])

theorem pr52360276169 : Nat.Prime 52360276169 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,13229,494749]},
    .lucas {root := 2, primeFactors := [2,3307]},
    .lucas {root := 2, primeFactors := [2,3,19,29]},
    .lucas {root := 2, primeFactors := [2,3,509]}])

theorem pr52368374759 : Nat.Prime 52368374759 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,7,534371171]},
    .lucas {root := 2, primeFactors := [2,5,53437117]},
    .lucas {root := 6, primeFactors := [2,3,4453093]},
    .lucas {root := 2, primeFactors := [2,3,7,41,431]}])

theorem pr52371029369 : Nat.Prime 52371029369 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,3313,282281]},
    .lucas {root := 10, primeFactors := [2,3,23]},
    .lucas {root := 3, primeFactors := [2,5,7057]},
    .lucas {root := 5, primeFactors := [2,3,7]}])

theorem pr52373615981 : Nat.Prime 52373615981 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,7,17,2179,10099]},
    .lucas {root := 7, primeFactors := [2,3,11]},
    .lucas {root := 2, primeFactors := [2,3,11,17]}])

theorem pr52377946651 : Nat.Prime 52377946651 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,3079,12601]},
    .lucas {root := 6, primeFactors := [2,3,19]},
    .lucas {root := 11, primeFactors := [2,3,5,7]}])

theorem pr52378453121 : Nat.Prime 52378453121 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,7,31,131,2879]},
    .lucas {root := 7, primeFactors := [2,1439]},
    .lucas {root := 7, primeFactors := [2,719]}])

theorem pr52380654101 : Nat.Prime 52380654101 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,523806541]},
    .lucas {root := 2, primeFactors := [2,3,5,47,185747]},
    .lucas {root := 2, primeFactors := [2,11,8443]},
    .lucas {root := 2, primeFactors := [2,3,7,67]}])

theorem pr52388139931 : Nat.Prime 52388139931 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,7,17,229,64081]},
    .lucas {root := 11, primeFactors := [2,3,5,89]}])

theorem pr52389435971 : Nat.Prime 52389435971 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,4051,1293247]},
    .lucas {root := 10, primeFactors := [2,3,5]},
    .lucas {root := 5, primeFactors := [2,3,887]}])

theorem pr52389675529 : Nat.Prime 52389675529 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,3,193,58603]},
    .lucas {root := 2, primeFactors := [2,3,9767]},
    .lucas {root := 5, primeFactors := [2,19,257]}])

theorem pr52390760801 : Nat.Prime 52390760801 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,7,1336499]},
    .lucas {root := 2, primeFactors := [2,19,35171]},
    .lucas {root := 2, primeFactors := [2,5,3517]},
    .lucas {root := 2, primeFactors := [2,3,293]}])

theorem pr52392935701 : Nat.Prime 52392935701 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,5,7,31,223,401]}])

theorem pr52394262139 : Nat.Prime 52394262139 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,509,5718649]},
    .lucas {root := 14, primeFactors := [2,3,13,18329]},
    .lucas {root := 3, primeFactors := [2,29,79]}])

theorem pr52394460049 : Nat.Prime 52394460049 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,3,7,6833,7607]},
    .lucas {root := 3, primeFactors := [2,7,61]},
    .lucas {root := 5, primeFactors := [2,3803]},
    .lucas {root := 2, primeFactors := [2,1901]},
    .lucas {root := 2, primeFactors := [2,5,19]}])

theorem pr52394825531 : Nat.Prime 52394825531 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,5239482553]},
    .lucas {root := 11, primeFactors := [2,3,17,4280623]},
    .lucas {root := 5, primeFactors := [2,3,23,31019]},
    .lucas {root := 2, primeFactors := [2,13,1193]},
    .lucas {root := 3, primeFactors := [2,149]}])

theorem pr52397174429 : Nat.Prime 52397174429 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,20089,652063]},
    .lucas {root := 7, primeFactors := [2,3,31]},
    .lucas {root := 3, primeFactors := [2,3,108677]},
    .lucas {root := 2, primeFactors := [2,101,269]}])

theorem pr52401112801 : Nat.Prime 52401112801 := by
  primality (cert := .witnesses [.lucas {root := 23, primeFactors := [2,3,5,17,1284341]},
    .lucas {root := 2, primeFactors := [2,5,64217]},
    .lucas {root := 3, primeFactors := [2,23,349]}])

theorem pr52403633129 : Nat.Prime 52403633129 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,11,29,151,19427]},
    .lucas {root := 2, primeFactors := [2,11,883]}])

theorem pr52404176309 : Nat.Prime 52404176309 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,11,1191004007]},
    .lucas {root := 5, primeFactors := [2,3701,160903]},
    .lucas {root := 2, primeFactors := [2,5,37]},
    .lucas {root := 5, primeFactors := [2,3,7,1277]},
    .lucas {root := 2, primeFactors := [2,11,29]}])

theorem pr52404753451 : Nat.Prime 52404753451 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,7,173,288493]},
    .lucas {root := 6, primeFactors := [2,3,29,829]}])

theorem pr52408819891 : Nat.Prime 52408819891 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,7,431,193013]},
    .lucas {root := 2, primeFactors := [2,73,661]}])

theorem pr52409223949 : Nat.Prime 52409223949 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,557,7840997]},
    .lucas {root := 2, primeFactors := [2,19,103171]},
    .lucas {root := 14, primeFactors := [2,3,5,19,181]}])

theorem pr52411213559 : Nat.Prime 52411213559 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,11,2053,1160413]},
    .lucas {root := 2, primeFactors := [2,3,19]},
    .lucas {root := 5, primeFactors := [2,3,11,59,149]}])

theorem pr52413368719 : Nat.Prime 52413368719 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,29,6869,43853]},
    .lucas {root := 2, primeFactors := [2,17,101]},
    .lucas {root := 2, primeFactors := [2,19,577]}])

theorem pr52424715139 : Nat.Prime 52424715139 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,1523,1931,2971]},
    .lucas {root := 2, primeFactors := [2,761]},
    .lucas {root := 2, primeFactors := [2,5,193]},
    .lucas {root := 10, primeFactors := [2,3,5,11]}])

theorem pr52426684441 : Nat.Prime 52426684441 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,13,11202283]},
    .lucas {root := 3, primeFactors := [2,3,7,13,977]}])

theorem pr52426953221 : Nat.Prime 52426953221 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,2621347661]},
    .lucas {root := 2, primeFactors := [2,5,2383,55001]},
    .lucas {root := 5, primeFactors := [2,3,397]},
    .lucas {root := 3, primeFactors := [2,5,11]}])

theorem pr52431108011 : Nat.Prime 52431108011 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,71,73846631]},
    .lucas {root := 11, primeFactors := [2,5,11,13,113,457]}])

theorem pr52432253231 : Nat.Prime 52432253231 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,5,7,17,44060717]},
    .lucas {root := 2, primeFactors := [2,7,83,18959]},
    .lucas {root := 13, primeFactors := [2,9479]},
    .lucas {root := 7, primeFactors := [2,7,677]}])

theorem pr52435744349 : Nat.Prime 52435744349 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,13,83,97,251,499]}])

theorem pr52440290761 : Nat.Prime 52440290761 := by
  primality (cert := .witnesses [.lucas {root := 14, primeFactors := [2,3,5,11,13,3055961]},
    .lucas {root := 6, primeFactors := [2,5,19,4021]},
    .lucas {root := 2, primeFactors := [2,3,5,67]}])

theorem pr52443623849 : Nat.Prime 52443623849 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,11,47,1123,1613]},
    .lucas {root := 2, primeFactors := [2,3,11,17]},
    .lucas {root := 3, primeFactors := [2,13,31]}])

theorem pr52444451879 : Nat.Prime 52444451879 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,7,13,83,167,20789]},
    .lucas {root := 2, primeFactors := [2,5197]},
    .lucas {root := 7, primeFactors := [2,3,433]}])

theorem pr52444869371 : Nat.Prime 52444869371 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,4027,1302331]},
    .lucas {root := 3, primeFactors := [2,3,11,61]},
    .lucas {root := 2, primeFactors := [2,3,5,43411]},
    .lucas {root := 3, primeFactors := [2,3,5,1447]},
    .lucas {root := 3, primeFactors := [2,3,241]}])

theorem pr52445435951 : Nat.Prime 52445435951 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,5,8089,129671]},
    .lucas {root := 17, primeFactors := [2,3,337]},
    .lucas {root := 11, primeFactors := [2,5,12967]},
    .lucas {root := 3, primeFactors := [2,3,2161]},
    .lucas {root := 23, primeFactors := [2,3,5]}])

theorem pr52447939769 : Nat.Prime 52447939769 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,936570353]},
    .lucas {root := 3, primeFactors := [2,131,263,1699]},
    .lucas {root := 3, primeFactors := [2,3,283]}])

theorem pr52449434689 : Nat.Prime 52449434689 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,7,17,31,74051]},
    .lucas {root := 6, primeFactors := [2,5,1481]},
    .lucas {root := 3, primeFactors := [2,5,37]}])

theorem pr52450937771 : Nat.Prime 52450937771 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,7,11,127,647,829]}])

theorem pr52452130859 : Nat.Prime 52452130859 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,26226065429]},
    .lucas {root := 2, primeFactors := [2,179,919,39857]},
    .lucas {root := 3, primeFactors := [2,47,53]}])

theorem pr52453366169 : Nat.Prime 52453366169 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,936667253]},
    .lucas {root := 2, primeFactors := [2,234166813]},
    .lucas {root := 2, primeFactors := [2,3,11,1193,1487]},
    .lucas {root := 3, primeFactors := [2,149]},
    .lucas {root := 5, primeFactors := [2,743]}])

theorem pr52457352799 : Nat.Prime 52457352799 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,1549,5644217]},
    .lucas {root := 2, primeFactors := [2,3,43]},
    .lucas {root := 3, primeFactors := [2,19,71,523]}])

theorem pr52462379129 : Nat.Prime 52462379129 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,67,97877573]},
    .lucas {root := 2, primeFactors := [2,13,89,21149]},
    .lucas {root := 3, primeFactors := [2,17,311]}])

theorem pr52471668131 : Nat.Prime 52471668131 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,7,107085037]},
    .lucas {root := 2, primeFactors := [2,3,31,287863]},
    .lucas {root := 3, primeFactors := [2,3,47977]},
    .lucas {root := 7, primeFactors := [2,3,1999]},
    .lucas {root := 3, primeFactors := [2,3,37]}])

theorem pr52481456761 : Nat.Prime 52481456761 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,5,647,675959]},
    .lucas {root := 7, primeFactors := [2,137,2467]},
    .lucas {root := 2, primeFactors := [2,3,137]}])

theorem pr52482865049 : Nat.Prime 52482865049 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,67,6257,15649]},
    .lucas {root := 3, primeFactors := [2,17,23]},
    .lucas {root := 11, primeFactors := [2,3,163]}])

theorem pr52484417561 : Nat.Prime 52484417561 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,17,77182967]},
    .lucas {root := 5, primeFactors := [2,7,839,6571]},
    .lucas {root := 3, primeFactors := [2,3,5,73]}])

theorem pr52485019469 : Nat.Prime 52485019469 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,30313,61837]},
    .lucas {root := 5, primeFactors := [2,3,421]},
    .lucas {root := 6, primeFactors := [2,3,5153]},
    .lucas {root := 5, primeFactors := [2,7,23]}])

theorem pr52486830899 : Nat.Prime 52486830899 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,23,137,257,1409]},
    .lucas {root := 3, primeFactors := [2,11]}])

theorem pr52487238151 : Nat.Prime 52487238151 := by
  primality (cert := .witnesses [.lucas {root := 12, primeFactors := [2,3,5,116638307]},
    .lucas {root := 2, primeFactors := [2,31,1881263]},
    .lucas {root := 5, primeFactors := [2,23,40897]},
    .lucas {root := 5, primeFactors := [2,3,71]}])

theorem pr52487374109 : Nat.Prime 52487374109 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13,29,34805951]},
    .lucas {root := 11, primeFactors := [2,5,696119]},
    .lucas {root := 7, primeFactors := [2,23,37,409]}])

theorem pr52491014729 : Nat.Prime 52491014729 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,307,21372563]},
    .lucas {root := 2, primeFactors := [2,41,71,3671]},
    .lucas {root := 13, primeFactors := [2,5,367]}])

theorem pr52492913059 : Nat.Prime 52492913059 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,33113,264211]},
    .lucas {root := 3, primeFactors := [2,4139]},
    .lucas {root := 2, primeFactors := [2,2069]},
    .lucas {root := 2, primeFactors := [2,11,47]},
    .lucas {root := 2, primeFactors := [2,3,5,8807]},
    .lucas {root := 5, primeFactors := [2,7,17,37]}])

theorem pr52493237039 : Nat.Prime 52493237039 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,11,29,59,1394539]},
    .lucas {root := 2, primeFactors := [2,3,67,3469]},
    .lucas {root := 2, primeFactors := [2,3,17]}])

theorem pr52494518729 : Nat.Prime 52494518729 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,6561814841]},
    .lucas {root := 6, primeFactors := [2,5,7,23435053]},
    .lucas {root := 2, primeFactors := [2,3,1952921]},
    .lucas {root := 3, primeFactors := [2,5,48823]},
    .lucas {root := 5, primeFactors := [2,3,79,103]}])

theorem pr52499400301 : Nat.Prime 52499400301 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,2239,26053]},
    .lucas {root := 3, primeFactors := [2,3,373]},
    .lucas {root := 2, primeFactors := [2,3,13,167]}])

theorem pr52499598409 : Nat.Prime 52499598409 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,113,6452753]},
    .lucas {root := 3, primeFactors := [2,43,83,113]}])

theorem pr52503967559 : Nat.Prime 52503967559 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,7,535754771]},
    .lucas {root := 2, primeFactors := [2,5,4567,11731]},
    .lucas {root := 3, primeFactors := [2,3,761]},
    .lucas {root := 3, primeFactors := [2,3,5,17,23]}])

theorem pr52513652869 : Nat.Prime 52513652869 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,17,257419867]},
    .lucas {root := 2, primeFactors := [2,3,11,19,103,1993]},
    .lucas {root := 5, primeFactors := [2,3,83]}])

theorem pr52515978829 : Nat.Prime 52515978829 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,709,6172541]},
    .lucas {root := 2, primeFactors := [2,5,11,28057]},
    .lucas {root := 5, primeFactors := [2,3,7,167]}])

theorem pr52516185829 : Nat.Prime 52516185829 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,17539,249521]},
    .lucas {root := 3, primeFactors := [2,3,37,79]},
    .lucas {root := 3, primeFactors := [2,5,3119]},
    .lucas {root := 7, primeFactors := [2,1559]},
    .lucas {root := 19, primeFactors := [2,19,41]}])

theorem pr52522785499 : Nat.Prime 52522785499 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,47981,182443]},
    .lucas {root := 2, primeFactors := [2,5,2399]},
    .lucas {root := 11, primeFactors := [2,11,109]},
    .lucas {root := 5, primeFactors := [2,3,13,2339]},
    .lucas {root := 2, primeFactors := [2,7,167]}])

theorem pr52524835879 : Nat.Prime 52524835879 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,41,11197,19069]},
    .lucas {root := 2, primeFactors := [2,3,311]},
    .lucas {root := 2, primeFactors := [2,3,7,227]}])

theorem pr52525811339 : Nat.Prime 52525811339 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,11,13,47,101,5527]},
    .lucas {root := 5, primeFactors := [2,3,307]}])

theorem pr52528183231 : Nat.Prime 52528183231 := by
  primality (cert := .witnesses [.lucas {root := 15, primeFactors := [2,3,5,1750939441]},
    .lucas {root := 14, primeFactors := [2,3,5,41,107,1663]},
    .lucas {root := 3, primeFactors := [2,3,277]}])

theorem pr52528221479 : Nat.Prime 52528221479 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,29,43,1033,20389]},
    .lucas {root := 5, primeFactors := [2,3,43]},
    .lucas {root := 6, primeFactors := [2,3,1699]},
    .lucas {root := 3, primeFactors := [2,3,283]}])

theorem pr52528969331 : Nat.Prime 52528969331 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,29,199,31387]},
    .lucas {root := 2, primeFactors := [2,3,5231]},
    .lucas {root := 7, primeFactors := [2,5,523]}])

theorem pr52533981499 : Nat.Prime 52533981499 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5273,1660471]},
    .lucas {root := 3, primeFactors := [2,659]},
    .lucas {root := 6, primeFactors := [2,3,5,7,7907]},
    .lucas {root := 2, primeFactors := [2,59,67]}])

theorem pr52542091379 : Nat.Prime 52542091379 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,7,3753006527]},
    .lucas {root := 5, primeFactors := [2,1876503263]},
    .lucas {root := 5, primeFactors := [2,938251631]},
    .lucas {root := 7, primeFactors := [2,5,59,277,5741]},
    .lucas {root := 2, primeFactors := [2,5,7,41]}])

theorem pr52547049151 : Nat.Prime 52547049151 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,607,577123]},
    .lucas {root := 2, primeFactors := [2,3,7,13,151]}])

theorem pr52549666979 : Nat.Prime 52549666979 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,29,5953,152197]},
    .lucas {root := 7, primeFactors := [2,3,31]},
    .lucas {root := 5, primeFactors := [2,3,11,1153]},
    .lucas {root := 5, primeFactors := [2,3]}])

theorem pr52551954019 : Nat.Prime 52551954019 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,23,9437,13451]},
    .lucas {root := 2, primeFactors := [2,7,337]},
    .lucas {root := 2, primeFactors := [2,5,269]}])

theorem pr52555784909 : Nat.Prime 52555784909 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,43,139,337,593]}])

theorem pr52558116781 : Nat.Prime 52558116781 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,13,67382201]},
    .lucas {root := 3, primeFactors := [2,5,336911]},
    .lucas {root := 7, primeFactors := [2,5,7,4813]},
    .lucas {root := 2, primeFactors := [2,3,401]}])

theorem pr52561548181 : Nat.Prime 52561548181 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,41,401,17761]},
    .lucas {root := 19, primeFactors := [2,3,5,37]}])

theorem pr52569023779 : Nat.Prime 52569023779 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,2920501321]},
    .lucas {root := 7, primeFactors := [2,3,5,11,31,149,479]}])

theorem pr52573948789 : Nat.Prime 52573948789 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,797,1097,5011]},
    .lucas {root := 3, primeFactors := [2,137]},
    .lucas {root := 2, primeFactors := [2,3,5,167]}])

theorem pr52579976941 : Nat.Prime 52579976941 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,17,3733,4603]},
    .lucas {root := 2, primeFactors := [2,3,311]},
    .lucas {root := 2, primeFactors := [2,3,13,59]}])

theorem pr52581749971 : Nat.Prime 52581749971 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,53,33070283]},
    .lucas {root := 2, primeFactors := [2,7,2362163]},
    .lucas {root := 2, primeFactors := [2,11,43,227]}])

theorem pr52588821209 : Nat.Prime 52588821209 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,11,85371463]},
    .lucas {root := 6, primeFactors := [2,3,11,101,1423]},
    .lucas {root := 3, primeFactors := [2,3,79]}])

theorem pr52589842429 : Nat.Prime 52589842429 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,97,45180277]},
    .lucas {root := 6, primeFactors := [2,3,3765023]},
    .lucas {root := 5, primeFactors := [2,227,8293]},
    .lucas {root := 2, primeFactors := [2,3,691]}])

theorem pr52593608471 : Nat.Prime 52593608471 := by
  primality (cert := .witnesses [.lucas {root := 19, primeFactors := [2,5,13,73,5542003]},
    .lucas {root := 3, primeFactors := [2,3,151,2039]},
    .lucas {root := 7, primeFactors := [2,1019]}])

theorem pr52593743771 : Nat.Prime 52593743771 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,181,1523,19079]},
    .lucas {root := 2, primeFactors := [2,761]},
    .lucas {root := 7, primeFactors := [2,9539]},
    .lucas {root := 2, primeFactors := [2,19,251]}])

theorem pr52595630359 : Nat.Prime 52595630359 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,59,148575227]},
    .lucas {root := 2, primeFactors := [2,41,1811893]},
    .lucas {root := 2, primeFactors := [2,3,150991]},
    .lucas {root := 3, primeFactors := [2,3,5,7,719]}])

theorem pr52610396879 : Nat.Prime 52610396879 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,13,59,34296217]},
    .lucas {root := 10, primeFactors := [2,3,19,75211]},
    .lucas {root := 2, primeFactors := [2,3,5,23,109]}])

theorem pr52614182221 : Nat.Prime 52614182221 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,23,71,536989]},
    .lucas {root := 7, primeFactors := [2,3,73,613]}])

theorem pr52617947719 : Nat.Prime 52617947719 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,1252808279]},
    .lucas {root := 7, primeFactors := [2,626404139]},
    .lucas {root := 2, primeFactors := [2,53,5909473]},
    .lucas {root := 5, primeFactors := [2,3,17,71]}])

theorem pr52627829689 : Nat.Prime 52627829689 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,7,43,2428379]},
    .lucas {root := 2, primeFactors := [2,1214189]},
    .lucas {root := 2, primeFactors := [2,303547]},
    .lucas {root := 2, primeFactors := [2,3,50591]},
    .lucas {root := 7, primeFactors := [2,5,5059]},
    .lucas {root := 2, primeFactors := [2,3,281]}])

theorem pr52631933509 : Nat.Prime 52631933509 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,11,2712427]},
    .lucas {root := 2, primeFactors := [2,3,61,7411]},
    .lucas {root := 2, primeFactors := [2,3,5,13,19]}])

theorem pr52634937119 : Nat.Prime 52634937119 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,26317468559]},
    .lucas {root := 7, primeFactors := [2,37,355641467]},
    .lucas {root := 2, primeFactors := [2,673,264221]},
    .lucas {root := 3, primeFactors := [2,5,11,1201]},
    .lucas {root := 11, primeFactors := [2,3,5]}])

theorem pr52635325219 : Nat.Prime 52635325219 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,1253222029]},
    .lucas {root := 2, primeFactors := [2,3,601,57923]},
    .lucas {root := 2, primeFactors := [2,28961]},
    .lucas {root := 3, primeFactors := [2,5,181]}])

theorem pr52638150749 : Nat.Prime 52638150749 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,139,251,377183]},
    .lucas {root := 5, primeFactors := [2,13,89,163]}])

theorem pr52638887909 : Nat.Prime 52638887909 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,101,130294277]},
    .lucas {root := 2, primeFactors := [2,7,151,30817]},
    .lucas {root := 5, primeFactors := [2,3,107]}])

theorem pr52639518931 : Nat.Prime 52639518931 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,17,677,152459]},
    .lucas {root := 2, primeFactors := [2,31,2459]},
    .lucas {root := 2, primeFactors := [2,1229]},
    .lucas {root := 2, primeFactors := [2,307]}])

theorem pr52641058199 : Nat.Prime 52641058199 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,911,2633,10973]},
    .lucas {root := 3, primeFactors := [2,7,47]},
    .lucas {root := 2, primeFactors := [2,13,211]}])

theorem pr52644357611 : Nat.Prime 52644357611 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,13,1847,219251]},
    .lucas {root := 5, primeFactors := [2,13,71]},
    .lucas {root := 2, primeFactors := [2,5,877]}])

theorem pr52654699901 : Nat.Prime 52654699901 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,11,5683,8423]},
    .lucas {root := 2, primeFactors := [2,3,947]},
    .lucas {root := 5, primeFactors := [2,4211]},
    .lucas {root := 6, primeFactors := [2,5,421]}])

theorem pr52654703779 : Nat.Prime 52654703779 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,975087107]},
    .lucas {root := 2, primeFactors := [2,7,19,179,20479]},
    .lucas {root := 3, primeFactors := [2,3,3413]},
    .lucas {root := 2, primeFactors := [2,853]}])

theorem pr52656751219 : Nat.Prime 52656751219 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,17,23,29,31,24967]},
    .lucas {root := 3, primeFactors := [2,3,19,73]}])

theorem pr52681633751 : Nat.Prime 52681633751 := by
  primality (cert := .witnesses [.lucas {root := 19, primeFactors := [2,5,181,232847]},
    .lucas {root := 5, primeFactors := [2,116423]},
    .lucas {root := 5, primeFactors := [2,58211]},
    .lucas {root := 2, primeFactors := [2,5,5821]},
    .lucas {root := 6, primeFactors := [2,3,5,97]}])

theorem pr52686997001 : Nat.Prime 52686997001 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,11,23,29,43,167]}])

theorem pr52687473109 : Nat.Prime 52687473109 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,17,258271927]},
    .lucas {root := 3, primeFactors := [2,3,11,61,64151]},
    .lucas {root := 17, primeFactors := [2,5,1283]},
    .lucas {root := 2, primeFactors := [2,641]}])

theorem pr52689030731 : Nat.Prime 52689030731 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,7,752700439]},
    .lucas {root := 3, primeFactors := [2,3,7,23,28859]},
    .lucas {root := 2, primeFactors := [2,47,307]}])

theorem pr52689634201 : Nat.Prime 52689634201 := by
  primality (cert := .witnesses [.lucas {root := 22, primeFactors := [2,3,5,7,4181717]},
    .lucas {root := 2, primeFactors := [2,7,11,13577]},
    .lucas {root := 3, primeFactors := [2,1697]},
    .lucas {root := 3, primeFactors := [2,53]}])

theorem pr52696290401 : Nat.Prime 52696290401 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,13,5066951]},
    .lucas {root := 13, primeFactors := [2,5,7,31,467]}])

theorem pr52701771191 : Nat.Prime 52701771191 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,5,5270177119]},
    .lucas {root := 3, primeFactors := [2,3,878362853]},
    .lucas {root := 2, primeFactors := [2,53,4143221]},
    .lucas {root := 2, primeFactors := [2,5,23,9007]},
    .lucas {root := 3, primeFactors := [2,3,19,79]}])

theorem pr52704574831 : Nat.Prime 52704574831 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,195202129]},
    .lucas {root := 7, primeFactors := [2,3,11,173,2137]},
    .lucas {root := 10, primeFactors := [2,3,89]}])

theorem pr52705022189 : Nat.Prime 52705022189 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,13,144794017]},
    .lucas {root := 10, primeFactors := [2,3,23,21859]},
    .lucas {root := 2, primeFactors := [2,3,3643]},
    .lucas {root := 2, primeFactors := [2,3,607]}])

theorem pr52705068701 : Nat.Prime 52705068701 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,239,2205233]},
    .lucas {root := 3, primeFactors := [2,137827]},
    .lucas {root := 7, primeFactors := [2,3,13,19,31]}])

theorem pr52708175339 : Nat.Prime 52708175339 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,13,9679,29921]},
    .lucas {root := 3, primeFactors := [2,3,1613]},
    .lucas {root := 3, primeFactors := [2,13,31]},
    .lucas {root := 3, primeFactors := [2,5,11,17]}])

theorem pr52709364269 : Nat.Prime 52709364269 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,1197940097]},
    .lucas {root := 3, primeFactors := [2,23,43,9463]},
    .lucas {root := 3, primeFactors := [2,3,19,83]}])

theorem pr52710942181 : Nat.Prime 52710942181 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,13,67578131]},
    .lucas {root := 2, primeFactors := [2,5,6757813]},
    .lucas {root := 2, primeFactors := [2,3,29,6473]},
    .lucas {root := 3, primeFactors := [2,809]}])

theorem pr52712239519 : Nat.Prime 52712239519 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,14401,203351]},
    .lucas {root := 11, primeFactors := [2,3,5]},
    .lucas {root := 7, primeFactors := [2,5,7,83]}])

theorem pr52718843119 : Nat.Prime 52718843119 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,29,10733,28229]},
    .lucas {root := 2, primeFactors := [2,2683]},
    .lucas {root := 2, primeFactors := [2,3,149]},
    .lucas {root := 2, primeFactors := [2,7057]},
    .lucas {root := 5, primeFactors := [2,3,7]}])

theorem pr52719030211 : Nat.Prime 52719030211 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,7,11,22822091]},
    .lucas {root := 2, primeFactors := [2,5,1193,1913]},
    .lucas {root := 3, primeFactors := [2,149]},
    .lucas {root := 3, primeFactors := [2,239]}])

theorem pr52722708569 : Nat.Prime 52722708569 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,6590338571]},
    .lucas {root := 2, primeFactors := [2,5,71,857,10831]},
    .lucas {root := 7, primeFactors := [2,3,5,19]}])

theorem pr52723094009 : Nat.Prime 52723094009 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,13,31,269,60793]},
    .lucas {root := 5, primeFactors := [2,3,17,149]}])

theorem pr52723363639 : Nat.Prime 52723363639 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,11,29,37,53,1277]},
    .lucas {root := 2, primeFactors := [2,11,29]}])

theorem pr52730969831 : Nat.Prime 52730969831 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,5,7,11,137,419,1193]},
    .lucas {root := 3, primeFactors := [2,149]}])

theorem pr52731616741 : Nat.Prime 52731616741 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,5,11,79896389]},
    .lucas {root := 2, primeFactors := [2,11,13,23,6073]},
    .lucas {root := 10, primeFactors := [2,3,11,23]}])

theorem pr52731671701 : Nat.Prime 52731671701 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,5,809,217271]},
    .lucas {root := 13, primeFactors := [2,5,21727]},
    .lucas {root := 3, primeFactors := [2,3,17,71]}])

theorem pr52733098069 : Nat.Prime 52733098069 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,7,29,21647413]},
    .lucas {root := 2, primeFactors := [2,3,22271]},
    .lucas {root := 7, primeFactors := [2,5,17,131]}])

theorem pr52735713161 : Nat.Prime 52735713161 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,13,7801141]},
    .lucas {root := 2, primeFactors := [2,3,5,23,5653]},
    .lucas {root := 5, primeFactors := [2,3,157]}])

theorem pr52746210949 : Nat.Prime 52746210949 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,52711,83389]},
    .lucas {root := 23, primeFactors := [2,3,5,7,251]},
    .lucas {root := 2, primeFactors := [2,3,6949]},
    .lucas {root := 2, primeFactors := [2,3,193]}])

theorem pr52750772059 : Nat.Prime 52750772059 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,53,165882931]},
    .lucas {root := 2, primeFactors := [2,3,5,317,17443]},
    .lucas {root := 2, primeFactors := [2,3,17,19]}])

theorem pr52751001949 : Nat.Prime 52751001949 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,101,43523929]},
    .lucas {root := 19, primeFactors := [2,3,7,86357]},
    .lucas {root := 2, primeFactors := [2,21589]},
    .lucas {root := 2, primeFactors := [2,3,7,257]}])

theorem pr52751341571 : Nat.Prime 52751341571 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,23,1123,204233]},
    .lucas {root := 2, primeFactors := [2,3,11,17]},
    .lucas {root := 3, primeFactors := [2,7,521]}])

theorem pr52752698059 : Nat.Prime 52752698059 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,8792116343]},
    .lucas {root := 5, primeFactors := [2,37,41,337,8599]},
    .lucas {root := 3, primeFactors := [2,3,1433]},
    .lucas {root := 3, primeFactors := [2,179]}])

theorem pr52756940669 : Nat.Prime 52756940669 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,499,26431333]},
    .lucas {root := 2, primeFactors := [2,3,2202611]},
    .lucas {root := 2, primeFactors := [2,5,37,5953]},
    .lucas {root := 7, primeFactors := [2,3,31]}])

theorem pr52758258121 : Nat.Prime 52758258121 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,3,5,29,113,4969]},
    .lucas {root := 11, primeFactors := [2,3,23]}])

theorem pr52758304901 : Nat.Prime 52758304901 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,7,17,173,523]}])

theorem pr52758404771 : Nat.Prime 52758404771 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,127,41542051]},
    .lucas {root := 3, primeFactors := [2,3,5,11,17,1481]},
    .lucas {root := 3, primeFactors := [2,5,37]}])

theorem pr52761269611 : Nat.Prime 52761269611 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,7,43,1947629]},
    .lucas {root := 2, primeFactors := [2,486907]},
    .lucas {root := 2, primeFactors := [2,3,7,11593]},
    .lucas {root := 5, primeFactors := [2,3,7,23]}])

theorem pr52761769451 : Nat.Prime 52761769451 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,13,81171953]},
    .lucas {root := 3, primeFactors := [2,19,137,1949]},
    .lucas {root := 2, primeFactors := [2,487]}])

theorem pr52790015381 : Nat.Prime 52790015381 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,23,114760903]},
    .lucas {root := 3, primeFactors := [2,3,37,139,3719]},
    .lucas {root := 7, primeFactors := [2,11,13]}])

theorem pr52790053829 : Nat.Prime 52790053829 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,17,337,601,3833]},
    .lucas {root := 3, primeFactors := [2,479]}])

theorem pr52791245081 : Nat.Prime 52791245081 := by
  primality (cert := .witnesses [.lucas {root := 12, primeFactors := [2,5,7,97,103,113,167]}])

theorem pr52795399991 : Nat.Prime 52795399991 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,5,5279539999]},
    .lucas {root := 3, primeFactors := [2,3,879923333]},
    .lucas {root := 2, primeFactors := [2,17,131,98779]},
    .lucas {root := 2, primeFactors := [2,3,101,163]}])

theorem pr52796758999 : Nat.Prime 52796758999 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,31,59,523,9199]},
    .lucas {root := 3, primeFactors := [2,3,7,73]}])

theorem pr52797719101 : Nat.Prime 52797719101 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,7,25141771]},
    .lucas {root := 3, primeFactors := [2,3,5,279353]},
    .lucas {root := 3, primeFactors := [2,34919]},
    .lucas {root := 19, primeFactors := [2,13,17,79]}])

theorem pr52800929651 : Nat.Prime 52800929651 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,7,2789,54091]},
    .lucas {root := 2, primeFactors := [2,17,41]},
    .lucas {root := 3, primeFactors := [2,3,5,601]}])

theorem pr52802018891 : Nat.Prime 52802018891 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,5280201889]},
    .lucas {root := 22, primeFactors := [2,3,13,103,41077]},
    .lucas {root := 2, primeFactors := [2,3,7,163]}])

theorem pr52806392479 : Nat.Prime 52806392479 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,139699451]},
    .lucas {root := 2, primeFactors := [2,5,11,253999]},
    .lucas {root := 6, primeFactors := [2,3,103,137]}])

theorem pr52808984401 : Nat.Prime 52808984401 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,23,313,6113]},
    .lucas {root := 3, primeFactors := [2,191]}])

theorem pr52818165671 : Nat.Prime 52818165671 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,5,181,2789,10463]},
    .lucas {root := 2, primeFactors := [2,17,41]},
    .lucas {root := 5, primeFactors := [2,5231]},
    .lucas {root := 7, primeFactors := [2,5,523]}])

theorem pr52818630079 : Nat.Prime 52818630079 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,53,166096321]},
    .lucas {root := 29, primeFactors := [2,3,5,13,13309]},
    .lucas {root := 6, primeFactors := [2,3,1109]},
    .lucas {root := 2, primeFactors := [2,277]}])

theorem pr52823285279 : Nat.Prime 52823285279 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,5081,5198119]},
    .lucas {root := 3, primeFactors := [2,5,127]},
    .lucas {root := 3, primeFactors := [2,3,866353]},
    .lucas {root := 5, primeFactors := [2,3,18049]},
    .lucas {root := 13, primeFactors := [2,3,47]}])

theorem pr52823807129 : Nat.Prime 52823807129 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,6602975891]},
    .lucas {root := 6, primeFactors := [2,5,7,1249,10789]},
    .lucas {root := 7, primeFactors := [2,3,13]},
    .lucas {root := 2, primeFactors := [2,3,29,31]}])

theorem pr52825710029 : Nat.Prime 52825710029 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,13,6917,20981]},
    .lucas {root := 2, primeFactors := [2,7,13,19]},
    .lucas {root := 2, primeFactors := [2,5,1049]},
    .lucas {root := 3, primeFactors := [2,131]}])

theorem pr52835823101 : Nat.Prime 52835823101 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,23,22972097]},
    .lucas {root := 3, primeFactors := [2,7,47,1091]},
    .lucas {root := 2, primeFactors := [2,5,109]}])

theorem pr52842434699 : Nat.Prime 52842434699 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,859,30758111]},
    .lucas {root := 13, primeFactors := [2,5,619,4969]},
    .lucas {root := 11, primeFactors := [2,3,23]}])

theorem pr52843869371 : Nat.Prime 52843869371 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,1709,3092093]},
    .lucas {root := 3, primeFactors := [2,7,61]},
    .lucas {root := 2, primeFactors := [2,773023]},
    .lucas {root := 3, primeFactors := [2,3,128837]},
    .lucas {root := 2, primeFactors := [2,31,1039]},
    .lucas {root := 3, primeFactors := [2,3,173]}])

theorem pr52847957951 : Nat.Prime 52847957951 := by
  primality (cert := .witnesses [.lucas {root := 29, primeFactors := [2,5,2341,451499]},
    .lucas {root := 7, primeFactors := [2,3,5,13]},
    .lucas {root := 2, primeFactors := [2,225749]},
    .lucas {root := 2, primeFactors := [2,56437]},
    .lucas {root := 2, primeFactors := [2,3,4703]},
    .lucas {root := 5, primeFactors := [2,2351]},
    .lucas {root := 13, primeFactors := [2,5,47]}])

theorem pr52864189891 : Nat.Prime 52864189891 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,1531,1150973]},
    .lucas {root := 2, primeFactors := [2,3,5,17]},
    .lucas {root := 2, primeFactors := [2,59,4877]},
    .lucas {root := 2, primeFactors := [2,23,53]}])

theorem pr52865122931 : Nat.Prime 52865122931 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,991,5334523]},
    .lucas {root := 2, primeFactors := [2,3,889087]},
    .lucas {root := 5, primeFactors := [2,3,11,19,709]}])

theorem pr52868418149 : Nat.Prime 52868418149 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,13,23,139,181,251]}])

theorem pr52869012701 : Nat.Prime 52869012701 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,7,75527161]},
    .lucas {root := 7, primeFactors := [2,3,5,31,79,257]}])

theorem pr52869775771 : Nat.Prime 52869775771 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,7,17,383,12889]},
    .lucas {root := 13, primeFactors := [2,3,179]}])

theorem pr52870546129 : Nat.Prime 52870546129 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,31,35531281]},
    .lucas {root := 26, primeFactors := [2,3,5,61,809]}])

theorem pr52873977029 : Nat.Prime 52873977029 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,223,59275759]},
    .lucas {root := 3, primeFactors := [2,3,43,229751]},
    .lucas {root := 11, primeFactors := [2,5,919]}])

theorem pr52880256991 : Nat.Prime 52880256991 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,11,83,643547]},
    .lucas {root := 2, primeFactors := [2,233,1381]},
    .lucas {root := 2, primeFactors := [2,3,5,23]}])

theorem pr52886226881 : Nat.Prime 52886226881 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,149,307,3613]},
    .lucas {root := 2, primeFactors := [2,3,7,43]}])

theorem pr52894662739 : Nat.Prime 52894662739 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,139,63422857]},
    .lucas {root := 20, primeFactors := [2,3,7,17977]},
    .lucas {root := 5, primeFactors := [2,3,7,107]}])

theorem pr52894736561 : Nat.Prime 52894736561 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,67,9868421]},
    .lucas {root := 2, primeFactors := [2,5,601,821]}])

theorem pr52895484769 : Nat.Prime 52895484769 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,7,17,4630207]},
    .lucas {root := 10, primeFactors := [2,3,7,15749]},
    .lucas {root := 2, primeFactors := [2,31,127]}])

theorem pr52902153991 : Nat.Prime 52902153991 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,7,83971673]},
    .lucas {root := 3, primeFactors := [2,10496459]},
    .lucas {root := 2, primeFactors := [2,7,749747]},
    .lucas {root := 2, primeFactors := [2,229,1637]},
    .lucas {root := 2, primeFactors := [2,409]}])

theorem pr52907157109 : Nat.Prime 52907157109 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,13,167,676943]},
    .lucas {root := 7, primeFactors := [2,7,48353]},
    .lucas {root := 3, primeFactors := [2,1511]},
    .lucas {root := 11, primeFactors := [2,5,151]}])

theorem pr52912448969 : Nat.Prime 52912448969 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,6614056121]},
    .lucas {root := 6, primeFactors := [2,5,7,71,332699]},
    .lucas {root := 2, primeFactors := [2,166349]},
    .lucas {root := 2, primeFactors := [2,7,13,457]}])

theorem pr52914039449 : Nat.Prime 52914039449 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,41,367,439573]},
    .lucas {root := 5, primeFactors := [2,3,7,5233]},
    .lucas {root := 10, primeFactors := [2,3,109]}])

theorem pr52922615899 : Nat.Prime 52922615899 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,31,284530193]},
    .lucas {root := 3, primeFactors := [2,79,163,1381]},
    .lucas {root := 2, primeFactors := [2,3,5,23]}])

theorem pr52942584281 : Nat.Prime 52942584281 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,1323564607]},
    .lucas {root := 3, primeFactors := [2,3,7,13,73,11069]},
    .lucas {root := 2, primeFactors := [2,2767]},
    .lucas {root := 3, primeFactors := [2,3,461]}])

theorem pr52942610639 : Nat.Prime 52942610639 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,17,2069,752603]},
    .lucas {root := 2, primeFactors := [2,11,47]},
    .lucas {root := 2, primeFactors := [2,127,2963]},
    .lucas {root := 2, primeFactors := [2,1481]},
    .lucas {root := 3, primeFactors := [2,5,37]}])

theorem pr52943702699 : Nat.Prime 52943702699 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,4813,5500073]},
    .lucas {root := 2, primeFactors := [2,3,401]},
    .lucas {root := 3, primeFactors := [2,223,3083]},
    .lucas {root := 2, primeFactors := [2,23,67]}])

theorem pr52958046619 : Nat.Prime 52958046619 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,23,42639329]},
    .lucas {root := 3, primeFactors := [2,1332479]},
    .lucas {root := 7, primeFactors := [2,7,95177]},
    .lucas {root := 3, primeFactors := [2,11897]},
    .lucas {root := 3, primeFactors := [2,1487]},
    .lucas {root := 5, primeFactors := [2,743]}])

theorem pr52967816851 : Nat.Prime 52967816851 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,5,13,1867,14549]},
    .lucas {root := 2, primeFactors := [2,3,311]},
    .lucas {root := 2, primeFactors := [2,3637]},
    .lucas {root := 2, primeFactors := [2,3,101]}])

theorem pr52970000011 : Nat.Prime 52970000011 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,1765666667]},
    .lucas {root := 2, primeFactors := [2,3571,247223]},
    .lucas {root := 2, primeFactors := [2,3,5,7,17]},
    .lucas {root := 5, primeFactors := [2,71,1741]},
    .lucas {root := 2, primeFactors := [2,3,5,29]}])

theorem pr52972832149 : Nat.Prime 52972832149 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,14767,298937]},
    .lucas {root := 3, primeFactors := [2,3,23,107]},
    .lucas {root := 3, primeFactors := [2,11,43,79]}])

theorem pr52973203519 : Nat.Prime 52973203519 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,53,71,367,2131]},
    .lucas {root := 2, primeFactors := [2,3,5,71]}])

theorem pr52977174209 : Nat.Prime 52977174209 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,127,931123]},
    .lucas {root := 2, primeFactors := [2,3,43,401]}])

theorem pr52979891551 : Nat.Prime 52979891551 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,67,5271631]},
    .lucas {root := 3, primeFactors := [2,3,5,7,13,1931]},
    .lucas {root := 2, primeFactors := [2,5,193]}])

theorem pr52982679041 : Nat.Prime 52982679041 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,20696359]},
    .lucas {root := 6, primeFactors := [2,3,19,71,2557]},
    .lucas {root := 2, primeFactors := [2,3,71]}])

theorem pr52983956429 : Nat.Prime 52983956429 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13,101,10088339]},
    .lucas {root := 6, primeFactors := [2,13,53,7321]},
    .lucas {root := 7, primeFactors := [2,3,5,61]}])

theorem pr52984048609 : Nat.Prime 52984048609 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,183972391]},
    .lucas {root := 6, primeFactors := [2,3,5,7,197,4447]},
    .lucas {root := 3, primeFactors := [2,3,13,19]}])

theorem pr52990854019 : Nat.Prime 52990854019 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,1063,1319,6299]},
    .lucas {root := 3, primeFactors := [2,3,59]},
    .lucas {root := 13, primeFactors := [2,659]},
    .lucas {root := 2, primeFactors := [2,47,67]}])

theorem pr53001817051 : Nat.Prime 53001817051 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,7,13,167,23251]},
    .lucas {root := 2, primeFactors := [2,3,5,31]}])

theorem pr53001949601 : Nat.Prime 53001949601 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,601,110237]},
    .lucas {root := 2, primeFactors := [2,7,31,127]}])

theorem pr53002943639 : Nat.Prime 53002943639 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,17,36263,42989]},
    .lucas {root := 5, primeFactors := [2,18131]},
    .lucas {root := 7, primeFactors := [2,5,7,37]},
    .lucas {root := 2, primeFactors := [2,11,977]}])

theorem pr53010863219 : Nat.Prime 53010863219 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,131,202331539]},
    .lucas {root := 2, primeFactors := [2,3,11240641]},
    .lucas {root := 7, primeFactors := [2,3,5,1301]},
    .lucas {root := 2, primeFactors := [2,5,13]}])

theorem pr53013111409 : Nat.Prime 53013111409 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,3,31,43,59,151]}])

theorem pr53013547511 : Nat.Prime 53013547511 := by
  primality (cert := .witnesses [.lucas {root := 14, primeFactors := [2,5,7,11,337,204299]},
    .lucas {root := 2, primeFactors := [2,102149]},
    .lucas {root := 2, primeFactors := [2,25537]},
    .lucas {root := 10, primeFactors := [2,3,7,19]}])

theorem pr53015357711 : Nat.Prime 53015357711 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,5,7,757362253]},
    .lucas {root := 5, primeFactors := [2,3,63113521]},
    .lucas {root := 37, primeFactors := [2,3,5,17,31,499]}])

theorem pr53023830701 : Nat.Prime 53023830701 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,11069,47903]},
    .lucas {root := 2, primeFactors := [2,2767]},
    .lucas {root := 3, primeFactors := [2,3,461]},
    .lucas {root := 7, primeFactors := [2,43,557]}])

theorem pr53025229571 : Nat.Prime 53025229571 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,397,13356481]},
    .lucas {root := 7, primeFactors := [2,3,5,13913]},
    .lucas {root := 3, primeFactors := [2,37,47]}])

theorem pr53027151059 : Nat.Prime 53027151059 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,1873,2022239]},
    .lucas {root := 10, primeFactors := [2,3,13]},
    .lucas {root := 7, primeFactors := [2,199,5081]},
    .lucas {root := 3, primeFactors := [2,5,127]}])

theorem pr53029280519 : Nat.Prime 53029280519 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,26514640259]},
    .lucas {root := 2, primeFactors := [2,19,23,311,97547]},
    .lucas {root := 2, primeFactors := [2,17,19,151]}])

theorem pr53030912989 : Nat.Prime 53030912989 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,29,67,127,17909]},
    .lucas {root := 2, primeFactors := [2,11,37]}])

theorem pr53032919351 : Nat.Prime 53032919351 := by
  primality (cert := .witnesses [.lucas {root := 22, primeFactors := [2,5,211,5026817]},
    .lucas {root := 3, primeFactors := [2,4909]},
    .lucas {root := 6, primeFactors := [2,3,409]}])

theorem pr53033133229 : Nat.Prime 53033133229 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,29,257,592973]},
    .lucas {root := 2, primeFactors := [2,148243]},
    .lucas {root := 2, primeFactors := [2,3,31,797]}])

theorem pr53036162741 : Nat.Prime 53036162741 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,11,241073467]},
    .lucas {root := 5, primeFactors := [2,3,101,397811]},
    .lucas {root := 2, primeFactors := [2,5,7,5683]},
    .lucas {root := 2, primeFactors := [2,3,947]}])

theorem pr53038714021 : Nat.Prime 53038714021 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,23971,36877]},
    .lucas {root := 10, primeFactors := [2,3,5,17,47]},
    .lucas {root := 2, primeFactors := [2,3,7,439]}])

theorem pr53038899299 : Nat.Prime 53038899299 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,11,29,11876153]},
    .lucas {root := 3, primeFactors := [2,67,22157]},
    .lucas {root := 2, primeFactors := [2,29,191]}])

theorem pr53043061961 : Nat.Prime 53043061961 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,7,2131,88897]},
    .lucas {root := 2, primeFactors := [2,3,5,71]},
    .lucas {root := 11, primeFactors := [2,3,463]}])

theorem pr53046960839 : Nat.Prime 53046960839 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,26523480419]},
    .lucas {root := 2, primeFactors := [2,43,308412563]},
    .lucas {root := 2, primeFactors := [2,83,197,9431]},
    .lucas {root := 7, primeFactors := [2,5,23,41]}])

theorem pr53049009361 : Nat.Prime 53049009361 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,499,442961]},
    .lucas {root := 3, primeFactors := [2,5,7,113]}])

theorem pr53050866839 : Nat.Prime 53050866839 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,677,4759,8233]},
    .lucas {root := 3, primeFactors := [2,3,13,61]},
    .lucas {root := 10, primeFactors := [2,3,7]}])

theorem pr53061525809 : Nat.Prime 53061525809 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,17,9011,21649]},
    .lucas {root := 2, primeFactors := [2,5,17,53]},
    .lucas {root := 14, primeFactors := [2,3,11,41]}])

theorem pr53062899979 : Nat.Prime 53062899979 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,11,179,239,18793]},
    .lucas {root := 5, primeFactors := [2,3,29]}])

theorem pr53070837751 : Nat.Prime 53070837751 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,7,3369577]},
    .lucas {root := 5, primeFactors := [2,3,7,31,647]}])

theorem pr53071768549 : Nat.Prime 53071768549 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,467,3156779]},
    .lucas {root := 2, primeFactors := [2,1578389]},
    .lucas {root := 2, primeFactors := [2,7,8053]},
    .lucas {root := 2, primeFactors := [2,3,11,61]}])

theorem pr53081005339 : Nat.Prime 53081005339 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,29629,99529]},
    .lucas {root := 7, primeFactors := [2,3,823]},
    .lucas {root := 7, primeFactors := [2,3,11,13,29]}])

theorem pr53084921171 : Nat.Prime 53084921171 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,5,5308492117]},
    .lucas {root := 5, primeFactors := [2,3,442374343]},
    .lucas {root := 3, primeFactors := [2,3,73729057]},
    .lucas {root := 5, primeFactors := [2,3,191,4021]},
    .lucas {root := 2, primeFactors := [2,3,5,67]}])

theorem pr53087668871 : Nat.Prime 53087668871 := by
  primality (cert := .witnesses [.lucas {root := 23, primeFactors := [2,5,373,1997,7127]},
    .lucas {root := 2, primeFactors := [2,499]},
    .lucas {root := 5, primeFactors := [2,7,509]}])

theorem pr53088115471 : Nat.Prime 53088115471 := by
  primality (cert := .witnesses [.lucas {root := 21, primeFactors := [2,3,5,13,827,164599]},
    .lucas {root := 7, primeFactors := [2,3,7,3919]},
    .lucas {root := 3, primeFactors := [2,3,653]}])

theorem pr53092393339 : Nat.Prime 53092393339 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,823,10751801]},
    .lucas {root := 3, primeFactors := [2,5,53759]},
    .lucas {root := 17, primeFactors := [2,26879]},
    .lucas {root := 13, primeFactors := [2,89,151]}])

theorem pr53099447771 : Nat.Prime 53099447771 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,37,137,1047533]},
    .lucas {root := 2, primeFactors := [2,257,1019]}])

theorem pr53099634239 : Nat.Prime 53099634239 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,7,3792831017]},
    .lucas {root := 3, primeFactors := [2,13,36469529]},
    .lucas {root := 3, primeFactors := [2,389,11719]},
    .lucas {root := 6, primeFactors := [2,3,7,31]}])

theorem pr53103383051 : Nat.Prime 53103383051 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,17207,61723]},
    .lucas {root := 5, primeFactors := [2,7,1229]},
    .lucas {root := 2, primeFactors := [2,307]},
    .lucas {root := 5, primeFactors := [2,3,127]}])

theorem pr53104075709 : Nat.Prime 53104075709 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13276018927]},
    .lucas {root := 3, primeFactors := [2,3,233,3165479]},
    .lucas {root := 7, primeFactors := [2,53,29863]},
    .lucas {root := 10, primeFactors := [2,3,7,79]}])

theorem pr53105975609 : Nat.Prime 53105975609 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,12301,77093]},
    .lucas {root := 2, primeFactors := [2,3,5,41]},
    .lucas {root := 2, primeFactors := [2,19273]},
    .lucas {root := 5, primeFactors := [2,3,11,73]}])

theorem pr53108816641 : Nat.Prime 53108816641 := by
  primality (cert := .witnesses [.lucas {root := 28, primeFactors := [2,3,5,11,10391]},
    .lucas {root := 19, primeFactors := [2,5,1039]},
    .lucas {root := 3, primeFactors := [2,3,173]}])

theorem pr53109202981 : Nat.Prime 53109202981 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,751,1178633]},
    .lucas {root := 3, primeFactors := [2,7,13,1619]},
    .lucas {root := 2, primeFactors := [2,809]}])

theorem pr53109732769 : Nat.Prime 53109732769 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,23,24053321]},
    .lucas {root := 3, primeFactors := [2,5,601333]},
    .lucas {root := 2, primeFactors := [2,3,50111]},
    .lucas {root := 17, primeFactors := [2,5,5011]},
    .lucas {root := 2, primeFactors := [2,3,5,167]}])

theorem pr53114798161 : Nat.Prime 53114798161 := by
  primality (cert := .witnesses [.lucas {root := 14, primeFactors := [2,3,5,73770553]},
    .lucas {root := 5, primeFactors := [2,3,1024591]},
    .lucas {root := 7, primeFactors := [2,3,5,7,17,41]}])

theorem pr53115221699 : Nat.Prime 53115221699 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,7,11,157,2196841]},
    .lucas {root := 7, primeFactors := [2,3,5,18307]},
    .lucas {root := 11, primeFactors := [2,3,113]}])

theorem pr53115605891 : Nat.Prime 53115605891 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,1481,3586469]},
    .lucas {root := 3, primeFactors := [2,5,37]},
    .lucas {root := 2, primeFactors := [2,896617]},
    .lucas {root := 10, primeFactors := [2,3,7,593]}])

theorem pr53116058581 : Nat.Prime 53116058581 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,5,13,68097511]},
    .lucas {root := 6, primeFactors := [2,3,5,13,29,223]}])

theorem pr53126224199 : Nat.Prime 53126224199 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,43,5153,119881]},
    .lucas {root := 5, primeFactors := [2,7,23]},
    .lucas {root := 7, primeFactors := [2,3,5,37]}])

theorem pr53127133351 : Nat.Prime 53127133351 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,73,4851793]},
    .lucas {root := 5, primeFactors := [2,3,11,1021]}])

theorem pr53134593541 : Nat.Prime 53134593541 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,5,7,18072991]},
    .lucas {root := 3, primeFactors := [2,3,5,13,19,271]}])

theorem pr53145060869 : Nat.Prime 53145060869 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,593,22405169]},
    .lucas {root := 3, primeFactors := [2,29,109,443]}])

theorem pr53146613081 : Nat.Prime 53146613081 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,11,1879,64283]},
    .lucas {root := 6, primeFactors := [2,3,313]},
    .lucas {root := 2, primeFactors := [2,32141]},
    .lucas {root := 2, primeFactors := [2,5,1607]},
    .lucas {root := 5, primeFactors := [2,11,73]}])

theorem pr53148243671 : Nat.Prime 53148243671 := by
  primality (cert := .witnesses [.lucas {root := 29, primeFactors := [2,5,5314824367]},
    .lucas {root := 3, primeFactors := [2,3,14947,59263]},
    .lucas {root := 2, primeFactors := [2,3,47,53]},
    .lucas {root := 3, primeFactors := [2,3,7,17,83]}])

theorem pr53148771199 : Nat.Prime 53148771199 := by
  primality (cert := .witnesses [.lucas {root := 15, primeFactors := [2,3,2952709511]},
    .lucas {root := 11, primeFactors := [2,5,367,804553]},
    .lucas {root := 15, primeFactors := [2,3,7,4789]},
    .lucas {root := 2, primeFactors := [2,3,7,19]}])

theorem pr53152794281 : Nat.Prime 53152794281 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,1328819857]},
    .lucas {root := 5, primeFactors := [2,3,7,13,304217]},
    .lucas {root := 3, primeFactors := [2,11,3457]},
    .lucas {root := 7, primeFactors := [2,3]}])

theorem pr53155726609 : Nat.Prime 53155726609 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,1483,746737]},
    .lucas {root := 2, primeFactors := [2,3,13,19]},
    .lucas {root := 10, primeFactors := [2,3,47,331]}])

theorem pr53155977331 : Nat.Prime 53155977331 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,1771865911]},
    .lucas {root := 3, primeFactors := [2,3,5,3943,4993]},
    .lucas {root := 3, primeFactors := [2,3,73]},
    .lucas {root := 5, primeFactors := [2,3,13]}])

theorem pr53161273331 : Nat.Prime 53161273331 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,11,23,2833,7417]},
    .lucas {root := 5, primeFactors := [2,3,59]},
    .lucas {root := 5, primeFactors := [2,3,103]}])

theorem pr53163384499 : Nat.Prime 53163384499 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,359,1175297]},
    .lucas {root := 3, primeFactors := [2,4591]},
    .lucas {root := 11, primeFactors := [2,3,5,17]}])

theorem pr53166264881 : Nat.Prime 53166264881 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,20219,32869]},
    .lucas {root := 2, primeFactors := [2,11,919]},
    .lucas {root := 6, primeFactors := [2,3,11,83]}])

theorem pr53173865579 : Nat.Prime 53173865579 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,431,61686619]},
    .lucas {root := 3, primeFactors := [2,3,7,1468729]},
    .lucas {root := 13, primeFactors := [2,3,20399]},
    .lucas {root := 7, primeFactors := [2,7,31,47]}])

theorem pr53178283489 : Nat.Prime 53178283489 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,11,50358223]},
    .lucas {root := 3, primeFactors := [2,3,2797679]},
    .lucas {root := 11, primeFactors := [2,13,107603]},
    .lucas {root := 2, primeFactors := [2,11,67,73]}])

theorem pr53180504809 : Nat.Prime 53180504809 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,9629,230123]},
    .lucas {root := 2, primeFactors := [2,29,83]},
    .lucas {root := 2, primeFactors := [2,115061]},
    .lucas {root := 3, primeFactors := [2,5,11,523]}])

theorem pr53183936251 : Nat.Prime 53183936251 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,4727461]},
    .lucas {root := 10, primeFactors := [2,3,5,78791]},
    .lucas {root := 11, primeFactors := [2,5,7879]},
    .lucas {root := 3, primeFactors := [2,3,13,101]}])

end DC1429
