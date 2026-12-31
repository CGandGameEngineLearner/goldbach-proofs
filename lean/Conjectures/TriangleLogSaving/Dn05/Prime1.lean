import Mathlib
namespace DC1429

theorem pr23375920639 : Nat.Prime 23375920639 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,7,556569539]},
    .lucas {root := 2, primeFactors := [2,7,59,96259]},
    .lucas {root := 2, primeFactors := [2,3,61,263]}])

theorem pr23386993589 : Nat.Prime 23386993589 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,31,26943541]},
    .lucas {root := 2, primeFactors := [2,3,5,13,34543]},
    .lucas {root := 6, primeFactors := [2,3,19,101]}])

theorem pr23402443619 : Nat.Prime 23402443619 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,2753,4250353]},
    .lucas {root := 3, primeFactors := [2,43]},
    .lucas {root := 5, primeFactors := [2,3,73,1213]},
    .lucas {root := 2, primeFactors := [2,3,101]}])

theorem pr23423235067 : Nat.Prime 23423235067 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,7,11,16899881]},
    .lucas {root := 3, primeFactors := [2,5,409,1033]},
    .lucas {root := 5, primeFactors := [2,3,43]}])

theorem pr23510559577 : Nat.Prime 23510559577 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,7,139943807]},
    .lucas {root := 5, primeFactors := [2,643,108821]},
    .lucas {root := 2, primeFactors := [2,5,5441]},
    .lucas {root := 3, primeFactors := [2,5,17]}])

theorem pr23515792889 : Nat.Prime 23515792889 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,89,4718257]},
    .lucas {root := 5, primeFactors := [2,3,98297]},
    .lucas {root := 3, primeFactors := [2,11,1117]},
    .lucas {root := 2, primeFactors := [2,3,31]}])

theorem pr23525964109 : Nat.Prime 23525964109 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,31,7026871]},
    .lucas {root := 3, primeFactors := [2,3,5,71,3299]},
    .lucas {root := 2, primeFactors := [2,17,97]}])

theorem pr23531959369 : Nat.Prime 23531959369 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,17,19225457]},
    .lucas {root := 3, primeFactors := [2,31,83,467]}])

theorem pr23566041067 : Nat.Prime 23566041067 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,3927673511]},
    .lucas {root := 11, primeFactors := [2,5,10369,37879]},
    .lucas {root := 13, primeFactors := [2,3]},
    .lucas {root := 7, primeFactors := [2,3,59,107]}])

theorem pr23627542867 : Nat.Prime 23627542867 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,47,83785613]},
    .lucas {root := 2, primeFactors := [2,37,271,2089]},
    .lucas {root := 7, primeFactors := [2,3,29]}])

theorem pr23632616429 : Nat.Prime 23632616429 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5908154107]},
    .lucas {root := 2, primeFactors := [2,3,89,11063959]},
    .lucas {root := 3, primeFactors := [2,3,1843993]},
    .lucas {root := 5, primeFactors := [2,3,8537]},
    .lucas {root := 3, primeFactors := [2,11,97]}])

theorem pr23677274587 : Nat.Prime 23677274587 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,17,67,463,1069]},
    .lucas {root := 6, primeFactors := [2,3,89]}])

theorem pr23721093167 : Nat.Prime 23721093167 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,44867,264349]},
    .lucas {root := 2, primeFactors := [2,22433]},
    .lucas {root := 3, primeFactors := [2,701]},
    .lucas {root := 6, primeFactors := [2,3,7,1049]},
    .lucas {root := 3, primeFactors := [2,131]}])

theorem pr23732044009 : Nat.Prime 23732044009 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,988835167]},
    .lucas {root := 3, primeFactors := [2,3,11,4994117]},
    .lucas {root := 2, primeFactors := [2,1248529]},
    .lucas {root := 11, primeFactors := [2,3,19,37]}])

theorem pr23751474199 : Nat.Prime 23751474199 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,3958579033]},
    .lucas {root := 5, primeFactors := [2,3,164940793]},
    .lucas {root := 5, primeFactors := [2,3,1327,5179]},
    .lucas {root := 3, primeFactors := [2,3,13,17]},
    .lucas {root := 2, primeFactors := [2,3,863]}])

theorem pr23790188969 : Nat.Prime 23790188969 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,7,13,32678831]},
    .lucas {root := 22, primeFactors := [2,5,3267883]},
    .lucas {root := 2, primeFactors := [2,3,181549]},
    .lucas {root := 6, primeFactors := [2,3,41]}])

theorem pr24060251947 : Nat.Prime 24060251947 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,17,67,3520669]},
    .lucas {root := 17, primeFactors := [2,3,43,6823]},
    .lucas {root := 3, primeFactors := [2,3,379]}])

theorem pr24083049229 : Nat.Prime 24083049229 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,7,286702967]},
    .lucas {root := 5, primeFactors := [2,11,239,4957]},
    .lucas {root := 2, primeFactors := [2,3,7,59]}])

theorem pr24211135349 : Nat.Prime 24211135349 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,6052783837]},
    .lucas {root := 2, primeFactors := [2,3,11,17,29,281,331]}])

theorem pr24231832237 : Nat.Prime 24231832237 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,224368817]},
    .lucas {root := 5, primeFactors := [2,7,197,10169]},
    .lucas {root := 3, primeFactors := [2,31,41]}])

theorem pr24242725847 : Nat.Prime 24242725847 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,43,281892161]},
    .lucas {root := 3, primeFactors := [2,5,11,53,1511]},
    .lucas {root := 11, primeFactors := [2,5,151]}])

theorem pr24261314369 : Nat.Prime 24261314369 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,10891,34807]},
    .lucas {root := 2, primeFactors := [2,3,5,11]},
    .lucas {root := 3, primeFactors := [2,3,5801]},
    .lucas {root := 3, primeFactors := [2,5,29]}])

theorem pr24264091909 : Nat.Prime 24264091909 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,17,5663887]},
    .lucas {root := 3, primeFactors := [2,3,31,37,823]}])

theorem pr24290318669 : Nat.Prime 24290318669 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,11,107,737053]},
    .lucas {root := 5, primeFactors := [2,3,17,3613]},
    .lucas {root := 2, primeFactors := [2,3,7,43]}])

theorem pr24381576367 : Nat.Prime 24381576367 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,7,580513723]},
    .lucas {root := 2, primeFactors := [2,3,17,334783]},
    .lucas {root := 5, primeFactors := [2,3,7,2657]},
    .lucas {root := 3, primeFactors := [2,83]}])

theorem pr24406577197 : Nat.Prime 24406577197 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,12041,168913]},
    .lucas {root := 3, primeFactors := [2,5,7,43]},
    .lucas {root := 11, primeFactors := [2,3,17,23]}])

theorem pr24424731017 : Nat.Prime 24424731017 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,29,47,71,4507]},
    .lucas {root := 2, primeFactors := [2,3,751]}])

theorem pr24518568397 : Nat.Prime 24518568397 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,47,6210377]},
    .lucas {root := 3, primeFactors := [2,37,20981]},
    .lucas {root := 2, primeFactors := [2,5,1049]},
    .lucas {root := 3, primeFactors := [2,131]}])

theorem pr24525243047 : Nat.Prime 24525243047 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,1193,10278811]},
    .lucas {root := 3, primeFactors := [2,149]},
    .lucas {root := 10, primeFactors := [2,3,5,19,6011]},
    .lucas {root := 2, primeFactors := [2,5,601]}])

theorem pr24539995097 : Nat.Prime 24539995097 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,607,5053541]},
    .lucas {root := 2, primeFactors := [2,5,29,8713]},
    .lucas {root := 5, primeFactors := [2,3,11]}])

theorem pr24540573037 : Nat.Prime 24540573037 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,61,4789339]},
    .lucas {root := 2, primeFactors := [2,3,798223]},
    .lucas {root := 5, primeFactors := [2,3,173,769]}])

theorem pr24612218909 : Nat.Prime 24612218909 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,199,1499,20627]},
    .lucas {root := 2, primeFactors := [2,7,107]},
    .lucas {root := 2, primeFactors := [2,10313]},
    .lucas {root := 3, primeFactors := [2,1289]},
    .lucas {root := 6, primeFactors := [2,7,23]}])

theorem pr24627799397 : Nat.Prime 24627799397 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,6156949849]},
    .lucas {root := 13, primeFactors := [2,3,7,19,1928869]},
    .lucas {root := 2, primeFactors := [2,3,160739]},
    .lucas {root := 2, primeFactors := [2,80369]},
    .lucas {root := 3, primeFactors := [2,5023]},
    .lucas {root := 3, primeFactors := [2,3,31]}])

theorem pr24628006867 : Nat.Prime 24628006867 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,97,3371,12553]},
    .lucas {root := 2, primeFactors := [2,5,337]},
    .lucas {root := 5, primeFactors := [2,3,523]}])

theorem pr24687541387 : Nat.Prime 24687541387 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,47,1013,28807]},
    .lucas {root := 11, primeFactors := [2,3,4801]},
    .lucas {root := 7, primeFactors := [2,3,5]}])

theorem pr24699508859 : Nat.Prime 24699508859 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,29,449,948449]},
    .lucas {root := 3, primeFactors := [2,107,277]}])

theorem pr24707056519 : Nat.Prime 24707056519 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,419,3275929]},
    .lucas {root := 13, primeFactors := [2,3,173,263]}])

theorem pr24754820897 : Nat.Prime 24754820897 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,13,61,975521]},
    .lucas {root := 11, primeFactors := [2,5,7,13,67]}])

theorem pr24779647019 : Nat.Prime 24779647019 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,252853541]},
    .lucas {root := 3, primeFactors := [2,5,61,207257]},
    .lucas {root := 3, primeFactors := [2,7,3701]},
    .lucas {root := 2, primeFactors := [2,5,37]}])

theorem pr24797109979 : Nat.Prime 24797109979 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,4787,287783]},
    .lucas {root := 2, primeFactors := [2,2393]},
    .lucas {root := 3, primeFactors := [2,13,23]},
    .lucas {root := 5, primeFactors := [2,11,103,127]}])

theorem pr24856460927 : Nat.Prime 24856460927 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,11,61,18521953]},
    .lucas {root := 5, primeFactors := [2,3,29,6653]},
    .lucas {root := 2, primeFactors := [2,1663]},
    .lucas {root := 3, primeFactors := [2,3,277]}])

theorem pr24879306139 : Nat.Prime 24879306139 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,3,8363,495821]},
    .lucas {root := 2, primeFactors := [2,37,113]},
    .lucas {root := 2, primeFactors := [2,5,13,1907]},
    .lucas {root := 2, primeFactors := [2,953]}])

theorem pr24879537029 : Nat.Prime 24879537029 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,6219884257]},
    .lucas {root := 5, primeFactors := [2,3,64790461]},
    .lucas {root := 6, primeFactors := [2,3,5,7,51421]},
    .lucas {root := 2, primeFactors := [2,3,5,857]}])

theorem pr24936616927 : Nat.Prime 24936616927 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,13,227,469457]},
    .lucas {root := 3, primeFactors := [2,13,37,61]}])

theorem pr25016843779 : Nat.Prime 25016843779 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,157,26557159]},
    .lucas {root := 3, primeFactors := [2,3,4426193]},
    .lucas {root := 3, primeFactors := [2,276637]},
    .lucas {root := 2, primeFactors := [2,3,23053]},
    .lucas {root := 2, primeFactors := [2,3,17,113]}])

theorem pr25048864409 : Nat.Prime 25048864409 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,1579,1982969]},
    .lucas {root := 3, primeFactors := [2,3,263]},
    .lucas {root := 3, primeFactors := [2,13,23,829]}])

theorem pr25086678257 : Nat.Prime 25086678257 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,53,29583347]},
    .lucas {root := 2, primeFactors := [2,13,173,6577]},
    .lucas {root := 5, primeFactors := [2,3,137]}])

theorem pr25154822677 : Nat.Prime 25154822677 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,73,28715551]},
    .lucas {root := 3, primeFactors := [2,3,5,17,11261]},
    .lucas {root := 2, primeFactors := [2,5,563]}])

theorem pr25180584797 : Nat.Prime 25180584797 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,6295146199]},
    .lucas {root := 3, primeFactors := [2,3,11,61,1563623]},
    .lucas {root := 5, primeFactors := [2,29,26959]},
    .lucas {root := 6, primeFactors := [2,3,4493]},
    .lucas {root := 2, primeFactors := [2,1123]},
    .lucas {root := 2, primeFactors := [2,3,11,17]}])

theorem pr25257600919 : Nat.Prime 25257600919 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,11,71,1796671]},
    .lucas {root := 6, primeFactors := [2,3,5,19963]},
    .lucas {root := 2, primeFactors := [2,3,1109]},
    .lucas {root := 2, primeFactors := [2,277]}])

theorem pr25265670389 : Nat.Prime 25265670389 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,443,1091,1867]},
    .lucas {root := 2, primeFactors := [2,5,109]},
    .lucas {root := 2, primeFactors := [2,3,311]}])

theorem pr25342878839 : Nat.Prime 25342878839 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,40627,311897]},
    .lucas {root := 2, primeFactors := [2,3,37,61]},
    .lucas {root := 3, primeFactors := [2,13,2999]},
    .lucas {root := 17, primeFactors := [2,1499]},
    .lucas {root := 2, primeFactors := [2,7,107]}])

theorem pr25363456049 : Nat.Prime 25363456049 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,4621621]},
    .lucas {root := 2, primeFactors := [2,3,5,17,23,197]}])

theorem pr25412935529 : Nat.Prime 25412935529 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3176616941]},
    .lucas {root := 2, primeFactors := [2,5,7,17,23,58031]},
    .lucas {root := 7, primeFactors := [2,5,7,829]}])

theorem pr25475966587 : Nat.Prime 25475966587 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,7,479,46901]},
    .lucas {root := 11, primeFactors := [2,5,7,67]}])

theorem pr25484474419 : Nat.Prime 25484474419 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,13,326724031]},
    .lucas {root := 3, primeFactors := [2,3,5,403363]},
    .lucas {root := 3, primeFactors := [2,3,22409]},
    .lucas {root := 3, primeFactors := [2,2801]},
    .lucas {root := 3, primeFactors := [2,5,7]}])

theorem pr25510960259 : Nat.Prime 25510960259 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,647,402343]},
    .lucas {root := 3, primeFactors := [2,3,67057]},
    .lucas {root := 5, primeFactors := [2,3,11,127]}])

theorem pr25563877697 : Nat.Prime 25563877697 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,29,31,63473]},
    .lucas {root := 3, primeFactors := [2,3967]},
    .lucas {root := 6, primeFactors := [2,3,661]}])

theorem pr25612036529 : Nat.Prime 25612036529 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,13,17,677,823]}])

theorem pr25620555599 : Nat.Prime 25620555599 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,11,9871,117979]},
    .lucas {root := 3, primeFactors := [2,3,5,7,47]},
    .lucas {root := 10, primeFactors := [2,3,7,53]}])

theorem pr25622581129 : Nat.Prime 25622581129 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,67,15934441]},
    .lucas {root := 35, primeFactors := [2,3,5,17,73,107]}])

theorem pr25662513377 : Nat.Prime 25662513377 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,801953543]},
    .lucas {root := 5, primeFactors := [2,13,113,272959]},
    .lucas {root := 3, primeFactors := [2,3,7,67,97]}])

theorem pr25698710137 : Nat.Prime 25698710137 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,11,97343599]},
    .lucas {root := 13, primeFactors := [2,3,11,17,101,859]}])

theorem pr25735049687 : Nat.Prime 25735049687 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,137,1481,63419]},
    .lucas {root := 3, primeFactors := [2,5,37]},
    .lucas {root := 2, primeFactors := [2,37,857]}])

theorem pr25767705167 : Nat.Prime 25767705167 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,7,3691,71237]},
    .lucas {root := 2, primeFactors := [2,3,5,41]},
    .lucas {root := 2, primeFactors := [2,11,1619]},
    .lucas {root := 2, primeFactors := [2,809]}])

theorem pr25805755739 : Nat.Prime 25805755739 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,7,10667,172801]},
    .lucas {root := 2, primeFactors := [2,5333]},
    .lucas {root := 2, primeFactors := [2,31,43]},
    .lucas {root := 7, primeFactors := [2,3,5]}])

theorem pr25871871029 : Nat.Prime 25871871029 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,6467967757]},
    .lucas {root := 2, primeFactors := [2,3,2351,76421]},
    .lucas {root := 13, primeFactors := [2,5,47]},
    .lucas {root := 3, primeFactors := [2,5,3821]},
    .lucas {root := 3, primeFactors := [2,5,191]}])

theorem pr25915610137 : Nat.Prime 25915610137 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,13,751,110603]},
    .lucas {root := 2, primeFactors := [2,17,3253]},
    .lucas {root := 2, primeFactors := [2,3,271]}])

theorem pr26005288037 : Nat.Prime 26005288037 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,13,53,14813]},
    .lucas {root := 2, primeFactors := [2,7,23]}])

theorem pr26112386777 : Nat.Prime 26112386777 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,199,2343179]},
    .lucas {root := 2, primeFactors := [2,17,68917]},
    .lucas {root := 5, primeFactors := [2,3,5743]},
    .lucas {root := 10, primeFactors := [2,3,11,29]}])

theorem pr26183376587 : Nat.Prime 26183376587 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,599,21855907]},
    .lucas {root := 3, primeFactors := [2,3,44971]},
    .lucas {root := 3, primeFactors := [2,3,5,1499]},
    .lucas {root := 2, primeFactors := [2,7,107]}])

theorem pr26190819449 : Nat.Prime 26190819449 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3273852431]},
    .lucas {root := 11, primeFactors := [2,5,23,79,180179]},
    .lucas {root := 2, primeFactors := [2,90089]},
    .lucas {root := 3, primeFactors := [2,11261]},
    .lucas {root := 2, primeFactors := [2,5,563]}])

theorem pr26329048439 : Nat.Prime 26329048439 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,7,11,29,5895443]},
    .lucas {root := 2, primeFactors := [2,7,421103]},
    .lucas {root := 5, primeFactors := [2,11,19141]},
    .lucas {root := 2, primeFactors := [2,3,5,11,29]}])

theorem pr26341240459 : Nat.Prime 26341240459 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,13,1499,225289]},
    .lucas {root := 2, primeFactors := [2,7,107]},
    .lucas {root := 43, primeFactors := [2,3,7,149]}])

theorem pr26381198999 : Nat.Prime 26381198999 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,7,11,41,379837]},
    .lucas {root := 2, primeFactors := [2,3,3517]},
    .lucas {root := 2, primeFactors := [2,3,293]}])

theorem pr26389622317 : Nat.Prime 26389622317 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,2199135193]},
    .lucas {root := 7, primeFactors := [2,3,29,3159677]},
    .lucas {root := 2, primeFactors := [2,13,60763]},
    .lucas {root := 3, primeFactors := [2,3,13,19,41]}])

theorem pr26406707839 : Nat.Prime 26406707839 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,3119,201581]},
    .lucas {root := 7, primeFactors := [2,1559]},
    .lucas {root := 19, primeFactors := [2,19,41]},
    .lucas {root := 2, primeFactors := [2,5,10079]},
    .lucas {root := 11, primeFactors := [2,5039]},
    .lucas {root := 11, primeFactors := [2,11,229]}])

theorem pr26486048989 : Nat.Prime 26486048989 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,67,224101]},
    .lucas {root := 6, primeFactors := [2,3,5,83]}])

theorem pr26570477057 : Nat.Prime 26570477057 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,41,137,9239]},
    .lucas {root := 19, primeFactors := [2,31,149]}])

theorem pr26642496479 : Nat.Prime 26642496479 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,13,1024711403]},
    .lucas {root := 2, primeFactors := [2,11,13,1367,2621]},
    .lucas {root := 5, primeFactors := [2,683]},
    .lucas {root := 2, primeFactors := [2,5,131]}])

theorem pr26650962077 : Nat.Prime 26650962077 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,617,10798607]},
    .lucas {root := 5, primeFactors := [2,7,13,59333]},
    .lucas {root := 2, primeFactors := [2,7,13,163]}])

theorem pr26683727677 : Nat.Prime 26683727677 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,42839,51907]},
    .lucas {root := 11, primeFactors := [2,21419]},
    .lucas {root := 2, primeFactors := [2,10709]},
    .lucas {root := 2, primeFactors := [2,2677]},
    .lucas {root := 2, primeFactors := [2,3,223]},
    .lucas {root := 11, primeFactors := [2,3,41,211]}])

theorem pr26753589209 : Nat.Prime 26753589209 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,107,31254193]},
    .lucas {root := 7, primeFactors := [2,3,127,1709]},
    .lucas {root := 3, primeFactors := [2,7,61]}])

theorem pr26836484287 : Nat.Prime 26836484287 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,1087,1613,2551]},
    .lucas {root := 3, primeFactors := [2,3,181]},
    .lucas {root := 3, primeFactors := [2,13,31]},
    .lucas {root := 6, primeFactors := [2,3,5,17]}])

theorem pr26862180157 : Nat.Prime 26862180157 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,7,47,271,8369]},
    .lucas {root := 3, primeFactors := [2,523]}])

theorem pr26891937767 : Nat.Prime 26891937767 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,827,1129,14401]},
    .lucas {root := 11, primeFactors := [2,3,47]},
    .lucas {root := 11, primeFactors := [2,3,5]}])

theorem pr26914588849 : Nat.Prime 26914588849 := by
  primality (cert := .witnesses [.lucas {root := 26, primeFactors := [2,3,7,59,61,2473]},
    .lucas {root := 5, primeFactors := [2,3,103]}])

theorem pr26917303487 : Nat.Prime 26917303487 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,43,167,1193,1571]},
    .lucas {root := 3, primeFactors := [2,149]},
    .lucas {root := 2, primeFactors := [2,5,157]}])

theorem pr26927379239 : Nat.Prime 26927379239 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,317,2659,15973]},
    .lucas {root := 2, primeFactors := [2,3,443]},
    .lucas {root := 7, primeFactors := [2,3,11]}])

theorem pr26943856847 : Nat.Prime 26943856847 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,43,149,271,7759]},
    .lucas {root := 3, primeFactors := [2,3,431]}])

theorem pr26950943779 : Nat.Prime 26950943779 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,11,17,83,251,1153]},
    .lucas {root := 5, primeFactors := [2,3]}])

theorem pr26998745089 : Nat.Prime 26998745089 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,7,127,4943]},
    .lucas {root := 7, primeFactors := [2,7,353]}])

theorem pr27011508829 : Nat.Prime 27011508829 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,17,2221,59617]},
    .lucas {root := 2, primeFactors := [2,3,5,37]},
    .lucas {root := 7, primeFactors := [2,3,23]}])

theorem pr27142828529 : Nat.Prime 27142828529 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,41,41376263]},
    .lucas {root := 5, primeFactors := [2,19,47,23167]},
    .lucas {root := 3, primeFactors := [2,3,11,13]}])

theorem pr27148214459 : Nat.Prime 27148214459 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,25121,540349]},
    .lucas {root := 3, primeFactors := [2,5,157]},
    .lucas {root := 6, primeFactors := [2,3,37,1217]},
    .lucas {root := 3, primeFactors := [2,19]}])

theorem pr27192160949 : Nat.Prime 27192160949 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,43,239,661481]},
    .lucas {root := 3, primeFactors := [2,5,23,719]}])

theorem pr27194274847 : Nat.Prime 27194274847 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,101,163,563]}])

theorem pr27224781719 : Nat.Prime 27224781719 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,13612390859]},
    .lucas {root := 2, primeFactors := [2,11,17,1433,2309]},
    .lucas {root := 3, primeFactors := [2,179]},
    .lucas {root := 2, primeFactors := [2,577]}])

theorem pr27253417889 : Nat.Prime 27253417889 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,43,19806263]},
    .lucas {root := 5, primeFactors := [2,7,1414733]},
    .lucas {root := 2, primeFactors := [2,11,37,79]}])

theorem pr27259394779 : Nat.Prime 27259394779 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,11,2185297]},
    .lucas {root := 5, primeFactors := [2,3,53,859]}])

theorem pr27268537969 : Nat.Prime 27268537969 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,7,67,73,5531]},
    .lucas {root := 10, primeFactors := [2,5,7,79]}])

theorem pr27306631189 : Nat.Prime 27306631189 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,29,127,205951]},
    .lucas {root := 6, primeFactors := [2,3,5,1373]},
    .lucas {root := 2, primeFactors := [2,7]}])

theorem pr27334177439 : Nat.Prime 27334177439 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,14369,951151]},
    .lucas {root := 3, primeFactors := [2,449]},
    .lucas {root := 3, primeFactors := [2,3,5,17,373]}])

theorem pr27379005679 : Nat.Prime 27379005679 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,2767,549713]},
    .lucas {root := 3, primeFactors := [2,3,461]},
    .lucas {root := 5, primeFactors := [2,17,43,47]}])

theorem pr27384169489 : Nat.Prime 27384169489 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,13,47,71,13151]},
    .lucas {root := 13, primeFactors := [2,5,263]}])

theorem pr27395214599 : Nat.Prime 27395214599 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,13697607299]},
    .lucas {root := 2, primeFactors := [2,109,62833061]},
    .lucas {root := 3, primeFactors := [2,5,449,6997]},
    .lucas {root := 5, primeFactors := [2,3,11,53]}])

theorem pr27444401597 : Nat.Prime 27444401597 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,23,193,1545641]},
    .lucas {root := 3, primeFactors := [2,5,17,2273]},
    .lucas {root := 3, primeFactors := [2,71]}])

theorem pr27452771669 : Nat.Prime 27452771669 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,980456131]},
    .lucas {root := 2, primeFactors := [2,3,5,17,227,941]}])

theorem pr27497964079 : Nat.Prime 27497964079 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,13,197,22093]},
    .lucas {root := 6, primeFactors := [2,3,7,263]}])

theorem pr27721349041 : Nat.Prime 27721349041 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,3,5,7,11,1500073]},
    .lucas {root := 5, primeFactors := [2,3,7,8929]},
    .lucas {root := 11, primeFactors := [2,3,31]}])

theorem pr27721371571 : Nat.Prime 27721371571 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,924045719]},
    .lucas {root := 7, primeFactors := [2,462022859]},
    .lucas {root := 2, primeFactors := [2,11,383,54833]},
    .lucas {root := 3, primeFactors := [2,23,149]}])

theorem pr27721661399 : Nat.Prime 27721661399 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,23,602644813]},
    .lucas {root := 2, primeFactors := [2,3,7,11,19,34327]},
    .lucas {root := 5, primeFactors := [2,3,1907]},
    .lucas {root := 2, primeFactors := [2,953]}])

theorem pr27745131829 : Nat.Prime 27745131829 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,1021,2264539]},
    .lucas {root := 2, primeFactors := [2,3,59,6397]},
    .lucas {root := 2, primeFactors := [2,3,13,41]}])

theorem pr27757744561 : Nat.Prime 27757744561 := by
  primality (cert := .witnesses [.lucas {root := 31, primeFactors := [2,3,5,7,13,41,10333]},
    .lucas {root := 5, primeFactors := [2,3,7,41]}])

theorem pr27784727039 : Nat.Prime 27784727039 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,13892363519]},
    .lucas {root := 11, primeFactors := [2,11,17,2185021]},
    .lucas {root := 6, primeFactors := [2,3,5,61,199]}])

theorem pr27805754551 : Nat.Prime 27805754551 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,7,23,823,1399]},
    .lucas {root := 13, primeFactors := [2,3,233]}])

theorem pr27943568339 : Nat.Prime 27943568339 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,17,29,4048619]},
    .lucas {root := 2, primeFactors := [2,7,17,17011]},
    .lucas {root := 2, primeFactors := [2,3,5,7]}])

theorem pr27962482259 : Nat.Prime 27962482259 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13981241129]},
    .lucas {root := 3, primeFactors := [2,1747655141]},
    .lucas {root := 3, primeFactors := [2,5,7,11,1134841]},
    .lucas {root := 26, primeFactors := [2,3,5,7,193]}])

theorem pr27963051769 : Nat.Prime 27963051769 := by
  primality (cert := .witnesses [.lucas {root := 19, primeFactors := [2,3,31,659,6337]},
    .lucas {root := 10, primeFactors := [2,3,11]}])

theorem pr27970876061 : Nat.Prime 27970876061 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,1398543803]},
    .lucas {root := 2, primeFactors := [2,673,1039037]},
    .lucas {root := 2, primeFactors := [2,67,3877]},
    .lucas {root := 2, primeFactors := [2,3,17,19]}])

theorem pr27978634571 : Nat.Prime 27978634571 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,137,3331,6131]},
    .lucas {root := 3, primeFactors := [2,3,5,37]},
    .lucas {root := 2, primeFactors := [2,5,613]}])

theorem pr28104586529 : Nat.Prime 28104586529 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,73,223,53951]},
    .lucas {root := 7, primeFactors := [2,5,13,83]}])

theorem pr28172811091 : Nat.Prime 28172811091 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,23,181,225581]},
    .lucas {root := 2, primeFactors := [2,5,11279]},
    .lucas {root := 7, primeFactors := [2,5639]},
    .lucas {root := 7, primeFactors := [2,2819]},
    .lucas {root := 2, primeFactors := [2,1409]},
    .lucas {root := 3, primeFactors := [2,11]}])

theorem pr28178606959 : Nat.Prime 28178606959 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,29,197,769,1069]},
    .lucas {root := 6, primeFactors := [2,3,89]}])

theorem pr28179005779 : Nat.Prime 28179005779 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,11,1021,19913]},
    .lucas {root := 3, primeFactors := [2,19,131]}])

theorem pr28248390361 : Nat.Prime 28248390361 := by
  primality (cert := .witnesses [.lucas {root := 19, primeFactors := [2,3,5,2906213]},
    .lucas {root := 2, primeFactors := [2,139,5227]},
    .lucas {root := 2, primeFactors := [2,3,13,67]}])

theorem pr28258688131 : Nat.Prime 28258688131 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,151,6238121]},
    .lucas {root := 3, primeFactors := [2,5,7,22279]},
    .lucas {root := 3, primeFactors := [2,3,47,79]}])

theorem pr28299933271 : Nat.Prime 28299933271 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,7,311,144439]},
    .lucas {root := 6, primeFactors := [2,3,7,19,181]}])

theorem pr28517821219 : Nat.Prime 28517821219 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,59,26852939]},
    .lucas {root := 2, primeFactors := [2,7,1918067]},
    .lucas {root := 2, primeFactors := [2,103,9311]},
    .lucas {root := 7, primeFactors := [2,5,7,19]}])

theorem pr28552128281 : Nat.Prime 28552128281 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,13,54907939]},
    .lucas {root := 2, primeFactors := [2,3,41,47,1583]},
    .lucas {root := 5, primeFactors := [2,7,113]}])

theorem pr28579769741 : Nat.Prime 28579769741 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,509,2807443]},
    .lucas {root := 2, primeFactors := [2,3,11,1289]},
    .lucas {root := 6, primeFactors := [2,7,23]}])

theorem pr28609988161 : Nat.Prime 28609988161 := by
  primality (cert := .witnesses [.lucas {root := 23, primeFactors := [2,3,5,13,17,134851]},
    .lucas {root := 2, primeFactors := [2,3,5,29,31]}])

theorem pr28616950781 : Nat.Prime 28616950781 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,11,1049,124001]},
    .lucas {root := 3, primeFactors := [2,131]},
    .lucas {root := 3, primeFactors := [2,5,31]}])

theorem pr28657004549 : Nat.Prime 28657004549 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,353,20295329]},
    .lucas {root := 3, primeFactors := [2,31,41,499]}])

theorem pr28668652921 : Nat.Prime 28668652921 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,26545049]},
    .lucas {root := 3, primeFactors := [2,1129,2939]},
    .lucas {root := 11, primeFactors := [2,3,47]},
    .lucas {root := 2, primeFactors := [2,13,113]}])

theorem pr28702069549 : Nat.Prime 28702069549 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,2391839129]},
    .lucas {root := 6, primeFactors := [2,7,223,191531]},
    .lucas {root := 2, primeFactors := [2,5,107,179]}])

theorem pr28707875849 : Nat.Prime 28707875849 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,523,1289,5323]},
    .lucas {root := 6, primeFactors := [2,7,23]},
    .lucas {root := 5, primeFactors := [2,3,887]}])

theorem pr28724524781 : Nat.Prime 28724524781 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,7,269,457,1669]},
    .lucas {root := 2, primeFactors := [2,3,139]}])

theorem pr28806253909 : Nat.Prime 28806253909 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,17,131,1077917]},
    .lucas {root := 2, primeFactors := [2,7,137,281]}])

theorem pr28827933661 : Nat.Prime 28827933661 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,23,6963269]},
    .lucas {root := 2, primeFactors := [2,13,17,7877]},
    .lucas {root := 2, primeFactors := [2,11,179]}])

theorem pr28912841431 : Nat.Prime 28912841431 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,11,53,1653107]},
    .lucas {root := 5, primeFactors := [2,7,13,31,293]}])

theorem pr28962866659 : Nat.Prime 28962866659 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,11,1361,322433]},
    .lucas {root := 3, primeFactors := [2,5,17]},
    .lucas {root := 7, primeFactors := [2,11,229]}])

theorem pr28996031269 : Nat.Prime 28996031269 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,268481771]},
    .lucas {root := 2, primeFactors := [2,5,26848177]},
    .lucas {root := 5, primeFactors := [2,3,23,83,293]}])

theorem pr29045759069 : Nat.Prime 29045759069 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,41,2857,61991]},
    .lucas {root := 11, primeFactors := [2,3,7,17]},
    .lucas {root := 13, primeFactors := [2,5,6199]},
    .lucas {root := 3, primeFactors := [2,3,1033]},
    .lucas {root := 5, primeFactors := [2,3,43]}])

theorem pr29053128649 : Nat.Prime 29053128649 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,131,9240817]},
    .lucas {root := 10, primeFactors := [2,3,13,59,251]}])

theorem pr29060105999 : Nat.Prime 29060105999 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,7,11,188701987]},
    .lucas {root := 5, primeFactors := [2,3,11,2859121]},
    .lucas {root := 7, primeFactors := [2,3,5,11,19]}])

theorem pr29086435771 : Nat.Prime 29086435771 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,7,17,1163923]},
    .lucas {root := 2, primeFactors := [2,3,17,11411]},
    .lucas {root := 7, primeFactors := [2,5,7,163]}])

theorem pr29102013971 : Nat.Prime 29102013971 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,149,19531553]},
    .lucas {root := 3, primeFactors := [2,269,2269]},
    .lucas {root := 2, primeFactors := [2,3,7]}])

theorem pr29175761099 : Nat.Prime 29175761099 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,2621,505979]},
    .lucas {root := 2, primeFactors := [2,5,131]},
    .lucas {root := 2, primeFactors := [2,11,109,211]}])

theorem pr29191636601 : Nat.Prime 29191636601 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,7,223,93503]},
    .lucas {root := 5, primeFactors := [2,46751]},
    .lucas {root := 11, primeFactors := [2,5,11,17]}])

theorem pr29227080359 : Nat.Prime 29227080359 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,7,197,2383,4447]},
    .lucas {root := 5, primeFactors := [2,3,397]},
    .lucas {root := 3, primeFactors := [2,3,13,19]}])

theorem pr29233841999 : Nat.Prime 29233841999 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,14616920999]},
    .lucas {root := 7, primeFactors := [2,137,983,54269]},
    .lucas {root := 2, primeFactors := [2,13567]},
    .lucas {root := 3, primeFactors := [2,3,7,17,19]}])

theorem pr29286306559 : Nat.Prime 29286306559 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,1259,1292309]},
    .lucas {root := 2, primeFactors := [2,17,37]},
    .lucas {root := 2, primeFactors := [2,323077]},
    .lucas {root := 5, primeFactors := [2,3,13,19,109]}])

theorem pr29293174619 : Nat.Prime 29293174619 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,33149,441841]},
    .lucas {root := 2, primeFactors := [2,8287]},
    .lucas {root := 3, primeFactors := [2,3,1381]},
    .lucas {root := 2, primeFactors := [2,3,5,23]},
    .lucas {root := 17, primeFactors := [2,3,5,7,263]}])

theorem pr29393251169 : Nat.Prime 29393251169 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,918539099]},
    .lucas {root := 2, primeFactors := [2,29,61,259621]},
    .lucas {root := 2, primeFactors := [2,3,5,4327]},
    .lucas {root := 3, primeFactors := [2,3,7,103]}])

theorem pr29423475689 : Nat.Prime 29423475689 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3677934461]},
    .lucas {root := 2, primeFactors := [2,5,5471,33613]},
    .lucas {root := 7, primeFactors := [2,5,547]},
    .lucas {root := 5, primeFactors := [2,3,2801]},
    .lucas {root := 3, primeFactors := [2,5,7]}])

theorem pr29439322109 : Nat.Prime 29439322109 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,199,317,2381]},
    .lucas {root := 3, primeFactors := [2,5,7,17]}])

theorem pr29468364371 : Nat.Prime 29468364371 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,859,971,3533]},
    .lucas {root := 2, primeFactors := [2,883]}])

theorem pr29522948251 : Nat.Prime 29522948251 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,2293,17167]},
    .lucas {root := 2, primeFactors := [2,3,191]},
    .lucas {root := 3, primeFactors := [2,3,2861]},
    .lucas {root := 2, primeFactors := [2,5,11,13]}])

theorem pr29526883829 : Nat.Prime 29526883829 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13,567824689]},
    .lucas {root := 7, primeFactors := [2,3,1314409]},
    .lucas {root := 7, primeFactors := [2,3,54767]},
    .lucas {root := 5, primeFactors := [2,139,197]}])

theorem pr29595634571 : Nat.Prime 29595634571 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,2711,1091687]},
    .lucas {root := 7, primeFactors := [2,5,271]},
    .lucas {root := 5, primeFactors := [2,545843]},
    .lucas {root := 2, primeFactors := [2,11,43,577]}])

theorem pr29616176981 : Nat.Prime 29616176981 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,13,41,227,12239]},
    .lucas {root := 13, primeFactors := [2,29,211]}])

theorem pr29723666131 : Nat.Prime 29723666131 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,23,2099,6841]},
    .lucas {root := 2, primeFactors := [2,1049]},
    .lucas {root := 3, primeFactors := [2,131]},
    .lucas {root := 22, primeFactors := [2,3,5,19]}])

theorem pr29729267461 : Nat.Prime 29729267461 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,55054199]},
    .lucas {root := 7, primeFactors := [2,59,466561]},
    .lucas {root := 11, primeFactors := [2,3,5]}])

theorem pr29758756889 : Nat.Prime 29758756889 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,531406373]},
    .lucas {root := 2, primeFactors := [2,7,383,7079]},
    .lucas {root := 7, primeFactors := [2,3539]},
    .lucas {root := 2, primeFactors := [2,29,61]}])

theorem pr29824730321 : Nat.Prime 29824730321 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,7,11,349,13873]},
    .lucas {root := 5, primeFactors := [2,3,17]}])

theorem pr29829274309 : Nat.Prime 29829274309 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,73,11350561]},
    .lucas {root := 42, primeFactors := [2,3,5,13,17,107]}])

theorem pr29891099869 : Nat.Prime 29891099869 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,7,31,37,199,1559]},
    .lucas {root := 19, primeFactors := [2,19,41]}])

theorem pr29967489691 : Nat.Prime 29967489691 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,163,6128321]},
    .lucas {root := 3, primeFactors := [2,5,11,1741]},
    .lucas {root := 2, primeFactors := [2,3,5,29]}])

theorem pr29995212959 : Nat.Prime 29995212959 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,14997606479]},
    .lucas {root := 7, primeFactors := [2,43,797,218809]},
    .lucas {root := 7, primeFactors := [2,3,1013]}])

theorem pr30007868599 : Nat.Prime 30007868599 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,2591,643421]},
    .lucas {root := 7, primeFactors := [2,5,7,37]},
    .lucas {root := 3, primeFactors := [2,5,53,607]}])

theorem pr30017344121 : Nat.Prime 30017344121 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,1231,609613]},
    .lucas {root := 3, primeFactors := [2,3,5,41]},
    .lucas {root := 5, primeFactors := [2,3,37,1373]},
    .lucas {root := 2, primeFactors := [2,7]}])

theorem pr30078098671 : Nat.Prime 30078098671 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,1002603289]},
    .lucas {root := 19, primeFactors := [2,3,17,2457361]},
    .lucas {root := 17, primeFactors := [2,3,5,3413]},
    .lucas {root := 2, primeFactors := [2,853]}])

theorem pr30095811079 : Nat.Prime 30095811079 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5015968513]},
    .lucas {root := 10, primeFactors := [2,3,61,107069]},
    .lucas {root := 2, primeFactors := [2,13,29,71]}])

theorem pr30122129491 : Nat.Prime 30122129491 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,17,1721,34319]},
    .lucas {root := 3, primeFactors := [2,5,43]},
    .lucas {root := 19, primeFactors := [2,17159]},
    .lucas {root := 7, primeFactors := [2,23,373]}])

theorem pr30195147649 : Nat.Prime 30195147649 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,43,113,16183]},
    .lucas {root := 3, primeFactors := [2,3,29,31]}])

theorem pr30268850509 : Nat.Prime 30268850509 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,13,43,1504117]},
    .lucas {root := 7, primeFactors := [2,3,19,733]}])

theorem pr30277384901 : Nat.Prime 30277384901 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,7,37,1169011]},
    .lucas {root := 2, primeFactors := [2,3,5,31,419]}])

theorem pr30300913439 : Nat.Prime 30300913439 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,73,207540503]},
    .lucas {root := 5, primeFactors := [2,13,7982327]},
    .lucas {root := 5, primeFactors := [2,11,179,2027]},
    .lucas {root := 2, primeFactors := [2,1013]}])

theorem pr30360562391 : Nat.Prime 30360562391 := by
  primality (cert := .witnesses [.lucas {root := 19, primeFactors := [2,5,3036056239]},
    .lucas {root := 6, primeFactors := [2,3,31,37,307,479]}])

theorem pr30376365419 : Nat.Prime 30376365419 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,2169740387]},
    .lucas {root := 2, primeFactors := [2,11,29,3400847]},
    .lucas {root := 5, primeFactors := [2,1700423]},
    .lucas {root := 5, primeFactors := [2,850211]},
    .lucas {root := 6, primeFactors := [2,5,85021]},
    .lucas {root := 7, primeFactors := [2,3,5,13,109]}])

theorem pr30440880661 : Nat.Prime 30440880661 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,29,17494759]},
    .lucas {root := 3, primeFactors := [2,3,127,2551]},
    .lucas {root := 6, primeFactors := [2,3,5,17]}])

theorem pr30484128379 : Nat.Prime 30484128379 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,11,23,59,340369]},
    .lucas {root := 17, primeFactors := [2,3,7,1013]}])

theorem pr30489361691 : Nat.Prime 30489361691 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,3048936169]},
    .lucas {root := 7, primeFactors := [2,3,113,1124239]},
    .lucas {root := 3, primeFactors := [2,3,187373]},
    .lucas {root := 2, primeFactors := [2,139,337]}])

theorem pr30499532911 : Nat.Prime 30499532911 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,7,11,103,14243]},
    .lucas {root := 2, primeFactors := [2,7121]},
    .lucas {root := 3, primeFactors := [2,5,89]}])

theorem pr30507682591 : Nat.Prime 30507682591 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,5,7,11,353,4157]},
    .lucas {root := 2, primeFactors := [2,1039]},
    .lucas {root := 3, primeFactors := [2,3,173]}])

theorem pr30550031861 : Nat.Prime 30550031861 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,1527501593]},
    .lucas {root := 3, primeFactors := [2,449,425251]},
    .lucas {root := 7, primeFactors := [2,3,5,7]}])

theorem pr30588883121 : Nat.Prime 30588883121 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,23,41,405473]},
    .lucas {root := 3, primeFactors := [2,12671]},
    .lucas {root := 14, primeFactors := [2,5,7,181]}])

theorem pr30596285501 : Nat.Prime 30596285501 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,11,17,19249]},
    .lucas {root := 7, primeFactors := [2,3,401]}])

theorem pr30606185231 : Nat.Prime 30606185231 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,5,3060618523]},
    .lucas {root := 2, primeFactors := [2,3,13,39238699]},
    .lucas {root := 2, primeFactors := [2,3,439,14897]},
    .lucas {root := 3, primeFactors := [2,7,19]}])

theorem pr30616931659 : Nat.Prime 30616931659 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5102821943]},
    .lucas {root := 5, primeFactors := [2,89,28667539]},
    .lucas {root := 10, primeFactors := [2,3,73,21817]},
    .lucas {root := 7, primeFactors := [2,3,101]}])

theorem pr30689513189 : Nat.Prime 30689513189 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7672378297]},
    .lucas {root := 5, primeFactors := [2,3,11,19,1529581]},
    .lucas {root := 10, primeFactors := [2,3,5,13,37,53]}])

theorem pr30696670429 : Nat.Prime 30696670429 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,2558055869]},
    .lucas {root := 2, primeFactors := [2,639513967]},
    .lucas {root := 3, primeFactors := [2,3,7,13,131,8941]},
    .lucas {root := 6, primeFactors := [2,3,5,149]}])

theorem pr30705612811 : Nat.Prime 30705612811 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,1023520427]},
    .lucas {root := 2, primeFactors := [2,511760213]},
    .lucas {root := 2, primeFactors := [2,19,23,137,2137]},
    .lucas {root := 10, primeFactors := [2,3,89]}])

theorem pr30817901591 : Nat.Prime 30817901591 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,5,7,673,654169]},
    .lucas {root := 7, primeFactors := [2,3,97,281]}])

theorem pr30826223149 : Nat.Prime 30826223149 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,7,17,29,43787]},
    .lucas {root := 2, primeFactors := [2,21893]},
    .lucas {root := 2, primeFactors := [2,13,421]}])

theorem pr30827969041 : Nat.Prime 30827969041 := by
  primality (cert := .witnesses [.lucas {root := 37, primeFactors := [2,3,5,11,23,233,2179]},
    .lucas {root := 7, primeFactors := [2,3,11]}])

theorem pr30838638091 : Nat.Prime 30838638091 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,13,43,317,5801]},
    .lucas {root := 3, primeFactors := [2,5,29]}])

theorem pr30902878211 : Nat.Prime 30902878211 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,29,7187,14827]},
    .lucas {root := 2, primeFactors := [2,3593]},
    .lucas {root := 3, primeFactors := [2,449]},
    .lucas {root := 2, primeFactors := [2,3,7,353]}])

theorem pr30927552571 : Nat.Prime 30927552571 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,29,383,10313]},
    .lucas {root := 3, primeFactors := [2,1289]},
    .lucas {root := 6, primeFactors := [2,7,23]}])

theorem pr30941660839 : Nat.Prime 30941660839 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,11,29,16165967]},
    .lucas {root := 5, primeFactors := [2,37,218459]},
    .lucas {root := 2, primeFactors := [2,109229]},
    .lucas {root := 2, primeFactors := [2,7,47,83]}])

theorem pr31143148591 : Nat.Prime 31143148591 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,41,25319633]},
    .lucas {root := 5, primeFactors := [2,13,41,2969]},
    .lucas {root := 3, primeFactors := [2,7,53]}])

theorem pr31154994491 : Nat.Prime 31154994491 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,23977,129937]},
    .lucas {root := 5, primeFactors := [2,3,37]},
    .lucas {root := 7, primeFactors := [2,3,2707]},
    .lucas {root := 2, primeFactors := [2,3,11,41]}])

theorem pr31157228719 : Nat.Prime 31157228719 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,7,11,557,1223]},
    .lucas {root := 5, primeFactors := [2,13,47]}])

theorem pr31161174661 : Nat.Prime 31161174661 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,7,11,127,281]}])

theorem pr31174771679 : Nat.Prime 31174771679 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,15587385839]},
    .lucas {root := 7, primeFactors := [2,31,251409449]},
    .lucas {root := 3, primeFactors := [2,31426181]},
    .lucas {root := 2, primeFactors := [2,5,1571309]},
    .lucas {root := 2, primeFactors := [2,392827]},
    .lucas {root := 2, primeFactors := [2,3,7,47,199]}])

theorem pr31184704151 : Nat.Prime 31184704151 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,5,8677,71879]},
    .lucas {root := 2, primeFactors := [2,3,241]},
    .lucas {root := 11, primeFactors := [2,83,433]}])

theorem pr31205401039 : Nat.Prime 31205401039 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,7,82553971]},
    .lucas {root := 2, primeFactors := [2,3,5,2751799]},
    .lucas {root := 3, primeFactors := [2,3,7,65519]},
    .lucas {root := 11, primeFactors := [2,17,41,47]}])

theorem pr31234883171 : Nat.Prime 31234883171 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,20347,153511]},
    .lucas {root := 3, primeFactors := [2,3,3391]},
    .lucas {root := 3, primeFactors := [2,3,5,113]},
    .lucas {root := 7, primeFactors := [2,3,5,7,17,43]}])

theorem pr31237660711 : Nat.Prime 31237660711 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,1031,336649]},
    .lucas {root := 14, primeFactors := [2,5,103]},
    .lucas {root := 14, primeFactors := [2,3,13,83]}])

theorem pr31263887471 : Nat.Prime 31263887471 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,5,269,11622263]},
    .lucas {root := 5, primeFactors := [2,19,305849]},
    .lucas {root := 3, primeFactors := [2,38231]},
    .lucas {root := 13, primeFactors := [2,5,3823]},
    .lucas {root := 3, primeFactors := [2,3,7,13]}])

theorem pr31331858599 : Nat.Prime 31331858599 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,1740658811]},
    .lucas {root := 2, primeFactors := [2,5,11,709,2029]},
    .lucas {root := 2, primeFactors := [2,3,13]}])

theorem pr31351792211 : Nat.Prime 31351792211 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,3135179221]},
    .lucas {root := 6, primeFactors := [2,3,5,23,2271869]},
    .lucas {root := 2, primeFactors := [2,19,167,179]}])

theorem pr31380145999 : Nat.Prime 31380145999 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,37,239,591431]},
    .lucas {root := 7, primeFactors := [2,5,7,17,71]}])

theorem pr31398299819 : Nat.Prime 31398299819 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,131,119840839]},
    .lucas {root := 3, primeFactors := [2,3,13,499,3079]},
    .lucas {root := 6, primeFactors := [2,3,19]}])

theorem pr31486777141 : Nat.Prime 31486777141 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,7,13,563,10243]},
    .lucas {root := 7, primeFactors := [2,3,569]}])

theorem pr31496306659 : Nat.Prime 31496306659 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,10973,478391]},
    .lucas {root := 2, primeFactors := [2,13,211]},
    .lucas {root := 7, primeFactors := [2,5,11,4349]},
    .lucas {root := 2, primeFactors := [2,1087]},
    .lucas {root := 3, primeFactors := [2,3,181]}])

theorem pr31498811849 : Nat.Prime 31498811849 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,562478783]},
    .lucas {root := 5, primeFactors := [2,541,641,811]}])

theorem pr31513563899 : Nat.Prime 31513563899 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,557,28288657]},
    .lucas {root := 5, primeFactors := [2,3,11,5953]},
    .lucas {root := 7, primeFactors := [2,3,31]}])

theorem pr31564330519 : Nat.Prime 31564330519 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,7,37,53,179,2141]},
    .lucas {root := 2, primeFactors := [2,5,107]}])

theorem pr31564590791 : Nat.Prime 31564590791 := by
  primality (cert := .witnesses [.lucas {root := 26, primeFactors := [2,5,5569,566791]},
    .lucas {root := 13, primeFactors := [2,3,29]},
    .lucas {root := 7, primeFactors := [2,3,5,7,2699]},
    .lucas {root := 2, primeFactors := [2,19,71]}])

theorem pr31585787711 : Nat.Prime 31585787711 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,5,3158578771]},
    .lucas {root := 2, primeFactors := [2,3,5,2411,43669]},
    .lucas {root := 6, primeFactors := [2,5,241]},
    .lucas {root := 2, primeFactors := [2,3,1213]},
    .lucas {root := 2, primeFactors := [2,3,101]}])

theorem pr31601368199 : Nat.Prime 31601368199 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,41,385382539]},
    .lucas {root := 3, primeFactors := [2,3,21410141]},
    .lucas {root := 2, primeFactors := [2,5,17,62971]},
    .lucas {root := 10, primeFactors := [2,3,5,2099]},
    .lucas {root := 2, primeFactors := [2,1049]},
    .lucas {root := 3, primeFactors := [2,131]}])

theorem pr31606947041 : Nat.Prime 31606947041 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,43,4594033]},
    .lucas {root := 5, primeFactors := [2,3,61,523]}])

theorem pr31673077661 : Nat.Prime 31673077661 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,7,32319467]},
    .lucas {root := 2, primeFactors := [2,16159733]},
    .lucas {root := 2, primeFactors := [2,509,7937]},
    .lucas {root := 3, primeFactors := [2,31]}])

theorem pr31728389699 : Nat.Prime 31728389699 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,57251,277099]},
    .lucas {root := 2, primeFactors := [2,5,229]},
    .lucas {root := 2, primeFactors := [2,3,46183]},
    .lucas {root := 3, primeFactors := [2,3,43,179]}])

theorem pr31830029729 : Nat.Prime 31830029729 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,23,29,163,1307]},
    .lucas {root := 2, primeFactors := [2,653]}])

theorem pr31852874941 : Nat.Prime 31852874941 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,107,4961507]},
    .lucas {root := 2, primeFactors := [2,11,225523]},
    .lucas {root := 3, primeFactors := [2,3,11,17,67]}])

theorem pr31990347859 : Nat.Prime 31990347859 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,108810707]},
    .lucas {root := 2, primeFactors := [2,54405353]},
    .lucas {root := 3, primeFactors := [2,6800669]},
    .lucas {root := 3, primeFactors := [2,7,89,2729]},
    .lucas {root := 3, primeFactors := [2,11,31]}])

theorem pr32022433211 : Nat.Prime 32022433211 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,173,18510077]},
    .lucas {root := 2, primeFactors := [2,13,17,20939]},
    .lucas {root := 2, primeFactors := [2,19,29]}])

theorem pr32030689091 : Nat.Prime 32030689091 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,5,3203068909]},
    .lucas {root := 6, primeFactors := [2,3,13,29,708017]},
    .lucas {root := 3, primeFactors := [2,17,19,137]}])

theorem pr32060247059 : Nat.Prime 32060247059 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,31,73871537]},
    .lucas {root := 3, primeFactors := [2,37,124783]},
    .lucas {root := 3, primeFactors := [2,3,7,2971]},
    .lucas {root := 10, primeFactors := [2,3,5,11]}])

theorem pr32063446451 : Nat.Prime 32063446451 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,7,229,57149]},
    .lucas {root := 2, primeFactors := [2,7,13,157]}])

theorem pr32128391479 : Nat.Prime 32128391479 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,23,439,530329]},
    .lucas {root := 11, primeFactors := [2,3,19,1163]},
    .lucas {root := 5, primeFactors := [2,7,83]}])

theorem pr32154153599 : Nat.Prime 32154153599 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,7,163,331,42569]},
    .lucas {root := 3, primeFactors := [2,17,313]}])

theorem pr32200660841 : Nat.Prime 32200660841 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,17,137,179,1931]},
    .lucas {root := 2, primeFactors := [2,5,193]}])

theorem pr32231169721 : Nat.Prime 32231169721 := by
  primality (cert := .witnesses [.lucas {root := 19, primeFactors := [2,3,5,17,5266531]},
    .lucas {root := 2, primeFactors := [2,3,5,163,359]}])

theorem pr32239239191 : Nat.Prime 32239239191 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,5,317,10170107]},
    .lucas {root := 2, primeFactors := [2,641,7933]},
    .lucas {root := 2, primeFactors := [2,3,661]}])

theorem pr32314038919 : Nat.Prime 32314038919 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,15701671]},
    .lucas {root := 17, primeFactors := [2,3,5,59,2957]},
    .lucas {root := 2, primeFactors := [2,739]}])

theorem pr32316447641 : Nat.Prime 32316447641 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,41,131,359,419]}])

theorem pr32337024851 : Nat.Prime 32337024851 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,5,13,701,70969]},
    .lucas {root := 11, primeFactors := [2,3,2957]},
    .lucas {root := 2, primeFactors := [2,739]}])

theorem pr32386504331 : Nat.Prime 32386504331 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,17,991,192239]},
    .lucas {root := 11, primeFactors := [2,277,347]}])

theorem pr32389086599 : Nat.Prime 32389086599 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,11,1472231209]},
    .lucas {root := 13, primeFactors := [2,3,7,557,15733]},
    .lucas {root := 6, primeFactors := [2,3,19,23]}])

theorem pr32431136611 : Nat.Prime 32431136611 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,5,1081037887]},
    .lucas {root := 3, primeFactors := [2,3,180172981]},
    .lucas {root := 6, primeFactors := [2,3,5,13,37,2081]},
    .lucas {root := 3, primeFactors := [2,5,13]}])

theorem pr32451357371 : Nat.Prime 32451357371 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,8893,364909]},
    .lucas {root := 5, primeFactors := [2,3,13,19]},
    .lucas {root := 6, primeFactors := [2,3,47,647]}])

theorem pr32458043221 : Nat.Prime 32458043221 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,17,229,138959]},
    .lucas {root := 7, primeFactors := [2,17,61,67]}])

theorem pr32484529061 : Nat.Prime 32484529061 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,5,1624226453]},
    .lucas {root := 2, primeFactors := [2,406056613]},
    .lucas {root := 2, primeFactors := [2,3,13,2602927]},
    .lucas {root := 5, primeFactors := [2,3,41,3527]},
    .lucas {root := 5, primeFactors := [2,41,43]}])

theorem pr32491589419 : Nat.Prime 32491589419 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,73,79,313003]},
    .lucas {root := 2, primeFactors := [2,3,17389]},
    .lucas {root := 2, primeFactors := [2,3,7,23]}])

theorem pr32537446499 : Nat.Prime 32537446499 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,929,1213,14437]},
    .lucas {root := 2, primeFactors := [2,3,101]},
    .lucas {root := 5, primeFactors := [2,3,401]}])

theorem pr32585605331 : Nat.Prime 32585605331 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,3258560533]},
    .lucas {root := 2, primeFactors := [2,3,263,1032497]},
    .lucas {root := 3, primeFactors := [2,47,1373]},
    .lucas {root := 2, primeFactors := [2,7]}])

theorem pr32594124401 : Nat.Prime 32594124401 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,81485311]},
    .lucas {root := 13, primeFactors := [2,3,5,47,57791]},
    .lucas {root := 26, primeFactors := [2,5,5779]},
    .lucas {root := 2, primeFactors := [2,3,107]}])

theorem pr32670852061 : Nat.Prime 32670852061 := by
  primality (cert := .witnesses [.lucas {root := 22, primeFactors := [2,3,5,7,11,7071613]},
    .lucas {root := 2, primeFactors := [2,3,257,2293]},
    .lucas {root := 2, primeFactors := [2,3,191]}])

theorem pr32672278939 : Nat.Prime 32672278939 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,13,877,477623]},
    .lucas {root := 5, primeFactors := [2,19,12569]},
    .lucas {root := 3, primeFactors := [2,1571]},
    .lucas {root := 2, primeFactors := [2,5,157]}])

theorem pr32708618489 : Nat.Prime 32708618489 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,13,44929421]},
    .lucas {root := 3, primeFactors := [2,5,2246471]},
    .lucas {root := 13, primeFactors := [2,5,277,811]}])

theorem pr32711223491 : Nat.Prime 32711223491 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,5,11,27034069]},
    .lucas {root := 2, primeFactors := [2,3,599,3761]},
    .lucas {root := 3, primeFactors := [2,5,47]}])

theorem pr32741273969 : Nat.Prime 32741273969 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,13,31,43,263,449]}])

theorem pr32784029851 : Nat.Prime 32784029851 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,11,13,31,47,1049]},
    .lucas {root := 3, primeFactors := [2,131]}])

theorem pr32838839461 : Nat.Prime 32838839461 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,7,313,83267]},
    .lucas {root := 2, primeFactors := [2,17,31,79]}])

theorem pr32845439831 : Nat.Prime 32845439831 := by
  primality (cert := .witnesses [.lucas {root := 21, primeFactors := [2,5,7,37,59,214943]},
    .lucas {root := 5, primeFactors := [2,7,13,1181]},
    .lucas {root := 7, primeFactors := [2,5,59]}])

theorem pr32889178939 : Nat.Prime 32889178939 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,7,11,53,1343183]},
    .lucas {root := 5, primeFactors := [2,671591]},
    .lucas {root := 7, primeFactors := [2,5,239,281]}])

theorem pr32989105291 : Nat.Prime 32989105291 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,1099636843]},
    .lucas {root := 2, primeFactors := [2,3,9539,19213]},
    .lucas {root := 2, primeFactors := [2,19,251]},
    .lucas {root := 5, primeFactors := [2,3,1601]},
    .lucas {root := 3, primeFactors := [2,5]}])

theorem pr33060502001 : Nat.Prime 33060502001 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,5,16530251]},
    .lucas {root := 2, primeFactors := [2,5,11,6011]},
    .lucas {root := 2, primeFactors := [2,5,601]}])

theorem pr33111855839 : Nat.Prime 33111855839 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,23,1201,599353]},
    .lucas {root := 11, primeFactors := [2,3,5]},
    .lucas {root := 5, primeFactors := [2,3,13,17,113]}])

theorem pr33164388251 : Nat.Prime 33164388251 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,7,2707297]},
    .lucas {root := 5, primeFactors := [2,3,28201]},
    .lucas {root := 11, primeFactors := [2,3,5,47]}])

theorem pr33314077301 : Nat.Prime 33314077301 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,7,2179,21841]},
    .lucas {root := 7, primeFactors := [2,3,11]},
    .lucas {root := 11, primeFactors := [2,3,5,7,13]}])

theorem pr33318727549 : Nat.Prime 33318727549 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,113,24571333]},
    .lucas {root := 5, primeFactors := [2,3,19,35923]},
    .lucas {root := 2, primeFactors := [2,3,5987]},
    .lucas {root := 2, primeFactors := [2,41,73]}])

theorem pr33354767801 : Nat.Prime 33354767801 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,166773839]},
    .lucas {root := 7, primeFactors := [2,7,11,29,107,349]}])

theorem pr33380276641 : Nat.Prime 33380276641 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,69542243]},
    .lucas {root := 2, primeFactors := [2,7,11,19,23767]},
    .lucas {root := 3, primeFactors := [2,3,17,233]}])

theorem pr33411236011 : Nat.Prime 33411236011 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,1113707867]},
    .lucas {root := 2, primeFactors := [2,61,419,21787]},
    .lucas {root := 23, primeFactors := [2,3,3631]},
    .lucas {root := 15, primeFactors := [2,3,5,11]}])

theorem pr33457492469 : Nat.Prime 33457492469 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,8364373117]},
    .lucas {root := 2, primeFactors := [2,3,11,17,19,196181]},
    .lucas {root := 3, primeFactors := [2,5,17,577]}])

theorem pr33459617791 : Nat.Prime 33459617791 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,8693,42767]},
    .lucas {root := 2, primeFactors := [2,41,53]},
    .lucas {root := 5, primeFactors := [2,21383]},
    .lucas {root := 5, primeFactors := [2,10691]},
    .lucas {root := 2, primeFactors := [2,5,1069]},
    .lucas {root := 6, primeFactors := [2,3,89]}])

theorem pr33470096059 : Nat.Prime 33470096059 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,31,79,1373]},
    .lucas {root := 2, primeFactors := [2,7]}])

theorem pr33544045859 : Nat.Prime 33544045859 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,37,453297917]},
    .lucas {root := 2, primeFactors := [2,43,239,11027]},
    .lucas {root := 2, primeFactors := [2,37,149]}])

theorem pr33616065281 : Nat.Prime 33616065281 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,7,43,87251]},
    .lucas {root := 2, primeFactors := [2,5,349]}])

theorem pr33624530879 : Nat.Prime 33624530879 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,29,457,1268563]},
    .lucas {root := 2, primeFactors := [2,3,211427]},
    .lucas {root := 2, primeFactors := [2,61,1733]},
    .lucas {root := 2, primeFactors := [2,433]}])

theorem pr33702546289 : Nat.Prime 33702546289 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,702136381]},
    .lucas {root := 14, primeFactors := [2,3,5,11,17,5689]},
    .lucas {root := 11, primeFactors := [2,3,79]}])

theorem pr33708396329 : Nat.Prime 33708396329 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,41,4463,23027]},
    .lucas {root := 5, primeFactors := [2,23,97]},
    .lucas {root := 2, primeFactors := [2,29,397]}])

theorem pr33888157651 : Nat.Prime 33888157651 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,97,258787]},
    .lucas {root := 3, primeFactors := [2,3,11,1307]},
    .lucas {root := 2, primeFactors := [2,653]}])

theorem pr33890872289 : Nat.Prime 33890872289 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,7,13,11638349]},
    .lucas {root := 2, primeFactors := [2,2909587]},
    .lucas {root := 2, primeFactors := [2,3,239,2029]},
    .lucas {root := 2, primeFactors := [2,3,13]}])

theorem pr33904052779 : Nat.Prime 33904052779 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,307,18406109]},
    .lucas {root := 2, primeFactors := [2,7,657361]},
    .lucas {root := 7, primeFactors := [2,3,5,11,83]}])

theorem pr33915608291 : Nat.Prime 33915608291 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,1249,2715421]},
    .lucas {root := 7, primeFactors := [2,3,13]},
    .lucas {root := 14, primeFactors := [2,3,5,167,271]}])

theorem pr33922137419 : Nat.Prime 33922137419 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13,5867,222379]},
    .lucas {root := 5, primeFactors := [2,7,419]},
    .lucas {root := 2, primeFactors := [2,3,13,2851]},
    .lucas {root := 2, primeFactors := [2,3,5,19]}])

theorem pr33924512581 : Nat.Prime 33924512581 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,5,7,47,1718567]},
    .lucas {root := 5, primeFactors := [2,73,79,149]}])

theorem pr33941145391 : Nat.Prime 33941145391 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,1131371513]},
    .lucas {root := 3, primeFactors := [2,1493,94723]},
    .lucas {root := 2, primeFactors := [2,373]},
    .lucas {root := 2, primeFactors := [2,3,15787]},
    .lucas {root := 2, primeFactors := [2,3,877]}])

theorem pr33972313891 : Nat.Prime 33972313891 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,587,1929149]},
    .lucas {root := 2, primeFactors := [2,13,23,1613]},
    .lucas {root := 3, primeFactors := [2,13,31]}])

theorem pr33985077631 : Nat.Prime 33985077631 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,7,103,1571201]},
    .lucas {root := 3, primeFactors := [2,5,491]}])

theorem pr34002414871 : Nat.Prime 34002414871 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,3449,328621]},
    .lucas {root := 3, primeFactors := [2,431]},
    .lucas {root := 6, primeFactors := [2,3,5,5477]},
    .lucas {root := 2, primeFactors := [2,37]}])

theorem pr34087949869 : Nat.Prime 34087949869 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,7,2441,166247]},
    .lucas {root := 6, primeFactors := [2,5,61]},
    .lucas {root := 5, primeFactors := [2,101,823]}])

theorem pr34107070979 : Nat.Prime 34107070979 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,83,127,227,7127]},
    .lucas {root := 5, primeFactors := [2,7,509]}])

theorem pr34116397331 : Nat.Prime 34116397331 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,53,64370561]},
    .lucas {root := 3, primeFactors := [2,5,23,4373]},
    .lucas {root := 2, primeFactors := [2,1093]},
    .lucas {root := 5, primeFactors := [2,3,7,13]}])

theorem pr34121783261 : Nat.Prime 34121783261 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,1706089163]},
    .lucas {root := 2, primeFactors := [2,17,3923,12791]},
    .lucas {root := 2, primeFactors := [2,37,53]},
    .lucas {root := 7, primeFactors := [2,5,1279]},
    .lucas {root := 3, primeFactors := [2,3,71]}])

theorem pr34165729751 : Nat.Prime 34165729751 := by
  primality (cert := .witnesses [.lucas {root := 29, primeFactors := [2,5,6863,19913]},
    .lucas {root := 5, primeFactors := [2,47,73]},
    .lucas {root := 3, primeFactors := [2,19,131]}])

theorem pr34167843649 : Nat.Prime 34167843649 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,3,653,90841]},
    .lucas {root := 17, primeFactors := [2,3,5,757]}])

theorem pr34195115789 : Nat.Prime 34195115789 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,64817,131891]},
    .lucas {root := 3, primeFactors := [2,4051]},
    .lucas {root := 10, primeFactors := [2,3,5]},
    .lucas {root := 6, primeFactors := [2,5,11,109]}])

theorem pr34198350521 : Nat.Prime 34198350521 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,2089,409267]},
    .lucas {root := 7, primeFactors := [2,3,29]},
    .lucas {root := 5, primeFactors := [2,3,11,13,53]}])

theorem pr34226986691 : Nat.Prime 34226986691 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,13,263284513]},
    .lucas {root := 10, primeFactors := [2,3,2742547]},
    .lucas {root := 2, primeFactors := [2,3,457091]},
    .lucas {root := 2, primeFactors := [2,5,43,1063]},
    .lucas {root := 3, primeFactors := [2,3,59]}])

theorem pr34232963581 : Nat.Prime 34232963581 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,17,29,42863]},
    .lucas {root := 5, primeFactors := [2,29,739]}])

theorem pr34242106771 : Nat.Prime 34242106771 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,5,97,3922349]},
    .lucas {root := 2, primeFactors := [2,980587]},
    .lucas {root := 2, primeFactors := [2,3,6053]},
    .lucas {root := 2, primeFactors := [2,17,89]}])

theorem pr34280199991 : Nat.Prime 34280199991 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,380891111]},
    .lucas {root := 19, primeFactors := [2,5,31,107,11483]},
    .lucas {root := 2, primeFactors := [2,5741]},
    .lucas {root := 2, primeFactors := [2,5,7,41]}])

theorem pr34352574481 : Nat.Prime 34352574481 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,3,5,7,47,145021]},
    .lucas {root := 2, primeFactors := [2,3,5,2417]},
    .lucas {root := 3, primeFactors := [2,151]}])

theorem pr34368783401 : Nat.Prime 34368783401 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,7,997,24623]},
    .lucas {root := 5, primeFactors := [2,13,947]}])

theorem pr34426340471 : Nat.Prime 34426340471 := by
  primality (cert := .witnesses [.lucas {root := 19, primeFactors := [2,5,23911,143977]},
    .lucas {root := 6, primeFactors := [2,3,5,797]},
    .lucas {root := 5, primeFactors := [2,3,7,857]}])

theorem pr34460832181 : Nat.Prime 34460832181 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,4409,130267]},
    .lucas {root := 3, primeFactors := [2,19,29]},
    .lucas {root := 5, primeFactors := [2,3,7237]},
    .lucas {root := 2, primeFactors := [2,3,67]}])

theorem pr34471532881 : Nat.Prime 34471532881 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,5,1773227]},
    .lucas {root := 2, primeFactors := [2,7,13,9743]},
    .lucas {root := 5, primeFactors := [2,4871]},
    .lucas {root := 11, primeFactors := [2,5,487]}])

theorem pr34694917843 : Nat.Prime 34694917843 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,13,444806639]},
    .lucas {root := 7, primeFactors := [2,251,886069]},
    .lucas {root := 2, primeFactors := [2,3,151,163]}])

theorem pr34694940373 : Nat.Prime 34694940373 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,71,40721761]},
    .lucas {root := 7, primeFactors := [2,3,5,28279]},
    .lucas {root := 3, primeFactors := [2,3,1571]},
    .lucas {root := 2, primeFactors := [2,5,157]}])

theorem pr34695230201 : Nat.Prime 34695230201 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,569,304879]},
    .lucas {root := 7, primeFactors := [2,3,7,17,61]}])

theorem pr34714272763 : Nat.Prime 34714272763 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,13,3803887]},
    .lucas {root := 3, primeFactors := [2,3,17,31,401]}])

theorem pr34718700631 : Nat.Prime 34718700631 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,1157290021]},
    .lucas {root := 2, primeFactors := [2,3,5,6429389]},
    .lucas {root := 2, primeFactors := [2,7,32803]},
    .lucas {root := 5, primeFactors := [2,3,7,11,71]}])

theorem pr34737010171 : Nat.Prime 34737010171 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,23,50343493]},
    .lucas {root := 2, primeFactors := [2,3,4195291]},
    .lucas {root := 7, primeFactors := [2,3,5,11,12713]},
    .lucas {root := 3, primeFactors := [2,7,227]}])

theorem pr34758295841 : Nat.Prime 34758295841 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,419,518471]},
    .lucas {root := 7, primeFactors := [2,5,139,373]}])

theorem pr34779323353 : Nat.Prime 34779323353 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,503,2880991]},
    .lucas {root := 6, primeFactors := [2,3,5,7,17,269]}])

theorem pr34886742481 : Nat.Prime 34886742481 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,5,29,59,28319]},
    .lucas {root := 7, primeFactors := [2,14159]},
    .lucas {root := 13, primeFactors := [2,7079]},
    .lucas {root := 7, primeFactors := [2,3539]},
    .lucas {root := 2, primeFactors := [2,29,61]}])

theorem pr34936051061 : Nat.Prime 34936051061 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,2531,690163]},
    .lucas {root := 2, primeFactors := [2,5,11,23]},
    .lucas {root := 3, primeFactors := [2,3,11,10457]},
    .lucas {root := 3, primeFactors := [2,1307]},
    .lucas {root := 2, primeFactors := [2,653]}])

theorem pr34944444863 : Nat.Prime 34944444863 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,17472222431]},
    .lucas {root := 11, primeFactors := [2,5,13,17,7905983]},
    .lucas {root := 7, primeFactors := [2,7,564713]},
    .lucas {root := 3, primeFactors := [2,70589]},
    .lucas {root := 2, primeFactors := [2,7,2521]},
    .lucas {root := 17, primeFactors := [2,3,5,7]}])

theorem pr34952203373 : Nat.Prime 34952203373 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,83,105277721]},
    .lucas {root := 6, primeFactors := [2,5,839,3137]},
    .lucas {root := 3, primeFactors := [2,7]}])

theorem pr35078155331 : Nat.Prime 35078155331 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,1483,2365351]},
    .lucas {root := 2, primeFactors := [2,3,13,19]},
    .lucas {root := 3, primeFactors := [2,3,5,13,1213]},
    .lucas {root := 2, primeFactors := [2,3,101]}])

theorem pr35079079223 : Nat.Prime 35079079223 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,11,1594503601]},
    .lucas {root := 7, primeFactors := [2,3,5,31,42863]},
    .lucas {root := 5, primeFactors := [2,29,739]}])

theorem pr35146379893 : Nat.Prime 35146379893 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,13,19,11857753]},
    .lucas {root := 5, primeFactors := [2,3,29,631]}])

theorem pr35152175761 : Nat.Prime 35152175761 := by
  primality (cert := .witnesses [.lucas {root := 21, primeFactors := [2,3,5,13,163,409]}])

theorem pr35152574581 : Nat.Prime 35152574581 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,139,1404979]},
    .lucas {root := 2, primeFactors := [2,3,23,10181]},
    .lucas {root := 2, primeFactors := [2,5,509]}])

theorem pr35221959163 : Nat.Prime 35221959163 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,13,1543,3613]},
    .lucas {root := 5, primeFactors := [2,3,257]},
    .lucas {root := 2, primeFactors := [2,3,7,43]}])

theorem pr35260172713 : Nat.Prime 35260172713 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,489724621]},
    .lucas {root := 18, primeFactors := [2,3,5,7,11,19,797]}])

end DC1429
