import Mathlib
namespace DC1429

theorem pr1815881 : Nat.Prime 1815881 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,11,4127]},
    .lucas {root := 5, primeFactors := [2,2063]},
    .lucas {root := 5, primeFactors := [2,1031]},
    .lucas {root := 14, primeFactors := [2,5,103]}])

theorem pr1822967 : Nat.Prime 1822967 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,307,2969]},
    .lucas {root := 3, primeFactors := [2,7,53]}])

theorem pr1825381 : Nat.Prime 1825381 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,10141]},
    .lucas {root := 2, primeFactors := [2,3,5,13]}])

theorem pr1827341 : Nat.Prime 1827341 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,91367]},
    .lucas {root := 11, primeFactors := [2,11,4153]},
    .lucas {root := 5, primeFactors := [2,3,173]}])

theorem pr1830013 : Nat.Prime 1830013 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,152501]},
    .lucas {root := 2, primeFactors := [2,5,61]}])

theorem pr1831339 : Nat.Prime 1831339 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,101741]},
    .lucas {root := 2, primeFactors := [2,5,5087]},
    .lucas {root := 5, primeFactors := [2,2543]},
    .lucas {root := 5, primeFactors := [2,31,41]}])

theorem pr1846153 : Nat.Prime 1846153 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,7,11,37]}])

theorem pr1846613 : Nat.Prime 1846613 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,461653]},
    .lucas {root := 2, primeFactors := [2,3,17,31,73]}])

theorem pr1852057 : Nat.Prime 1852057 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,29,887]}])

theorem pr1852373 : Nat.Prime 1852373 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,463093]},
    .lucas {root := 2, primeFactors := [2,3,7,37,149]}])

theorem pr1854029 : Nat.Prime 1854029 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,11,29,1453]},
    .lucas {root := 2, primeFactors := [2,3,11]}])

theorem pr1864253 : Nat.Prime 1864253 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13,35851]},
    .lucas {root := 2, primeFactors := [2,3,5,239]}])

theorem pr1867109 : Nat.Prime 1867109 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,466777]},
    .lucas {root := 5, primeFactors := [2,3,2161]},
    .lucas {root := 23, primeFactors := [2,3,5]}])

theorem pr1877959 : Nat.Prime 1877959 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,83,419]}])

theorem pr1883639 : Nat.Prime 1883639 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,67,14057]},
    .lucas {root := 3, primeFactors := [2,7,251]}])

theorem pr1888463 : Nat.Prime 1888463 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,17,67,829]}])

theorem pr1889999 : Nat.Prime 1889999 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,11,85909]},
    .lucas {root := 2, primeFactors := [2,3,7159]},
    .lucas {root := 3, primeFactors := [2,3,1193]},
    .lucas {root := 3, primeFactors := [2,149]}])

theorem pr1894063 : Nat.Prime 1894063 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,315677]},
    .lucas {root := 2, primeFactors := [2,78919]},
    .lucas {root := 3, primeFactors := [2,3,7,1879]},
    .lucas {root := 6, primeFactors := [2,3,313]}])

theorem pr1912919 : Nat.Prime 1912919 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,7,139,983]}])

theorem pr1920001 : Nat.Prime 1920001 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5]}])

theorem pr1931381 : Nat.Prime 1931381 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,11,8779]},
    .lucas {root := 11, primeFactors := [2,3,7,11,19]}])

theorem pr1941881 : Nat.Prime 1941881 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,43,1129]},
    .lucas {root := 11, primeFactors := [2,3,47]}])

theorem pr1943363 : Nat.Prime 1943363 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,23,83,509]}])

theorem pr1950889 : Nat.Prime 1950889 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,29,2803]},
    .lucas {root := 2, primeFactors := [2,3,467]}])

theorem pr1994569 : Nat.Prime 1994569 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,41,2027]},
    .lucas {root := 2, primeFactors := [2,1013]}])

theorem pr1997101 : Nat.Prime 1997101 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,7,317]}])

theorem pr2010887 : Nat.Prime 2010887 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,41,137,179]}])

theorem pr2016419 : Nat.Prime 2016419 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,1008209]},
    .lucas {root := 3, primeFactors := [2,61,1033]},
    .lucas {root := 5, primeFactors := [2,3,43]}])

theorem pr2025629 : Nat.Prime 2025629 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,19,2423]},
    .lucas {root := 5, primeFactors := [2,7,173]}])

theorem pr2029879 : Nat.Prime 2029879 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,112771]},
    .lucas {root := 2, primeFactors := [2,3,5,7,179]}])

theorem pr2035031 : Nat.Prime 2035031 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,5,109,1867]},
    .lucas {root := 2, primeFactors := [2,3,311]}])

theorem pr2040559 : Nat.Prime 2040559 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,13,26161]},
    .lucas {root := 13, primeFactors := [2,3,5,109]}])

theorem pr2059943 : Nat.Prime 2059943 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,19,151,359]}])

theorem pr2063863 : Nat.Prime 2063863 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,114659]},
    .lucas {root := 2, primeFactors := [2,57329]},
    .lucas {root := 3, primeFactors := [2,3583]},
    .lucas {root := 3, primeFactors := [2,3,199]}])

theorem pr2085197 : Nat.Prime 2085197 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,521299]},
    .lucas {root := 2, primeFactors := [2,3,28961]},
    .lucas {root := 3, primeFactors := [2,5,181]}])

theorem pr2087467 : Nat.Prime 2087467 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,37,9403]},
    .lucas {root := 3, primeFactors := [2,3,1567]},
    .lucas {root := 3, primeFactors := [2,3,29]}])

theorem pr2094751 : Nat.Prime 2094751 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,7,19]}])

theorem pr2103977 : Nat.Prime 2103977 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,37571]},
    .lucas {root := 2, primeFactors := [2,5,13,17]}])

theorem pr2117581 : Nat.Prime 2117581 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,29,1217]},
    .lucas {root := 3, primeFactors := [2,19]}])

theorem pr2128649 : Nat.Prime 2128649 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,266081]},
    .lucas {root := 3, primeFactors := [2,5,1663]},
    .lucas {root := 3, primeFactors := [2,3,277]}])

theorem pr2129821 : Nat.Prime 2129821 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,7,11,461]}])

theorem pr2142523 : Nat.Prime 2142523 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,37,3217]},
    .lucas {root := 5, primeFactors := [2,3,67]}])

theorem pr2167549 : Nat.Prime 2167549 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,180629]},
    .lucas {root := 2, primeFactors := [2,7,6451]},
    .lucas {root := 3, primeFactors := [2,3,5,43]}])

theorem pr2168483 : Nat.Prime 2168483 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,71,15271]},
    .lucas {root := 11, primeFactors := [2,3,5,509]}])

theorem pr2189177 : Nat.Prime 2189177 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,11,24877]},
    .lucas {root := 5, primeFactors := [2,3,691]}])

theorem pr2208653 : Nat.Prime 2208653 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,43,12841]},
    .lucas {root := 21, primeFactors := [2,3,5,107]}])

theorem pr2223079 : Nat.Prime 2223079 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,11,13,2591]},
    .lucas {root := 7, primeFactors := [2,5,7,37]}])

theorem pr2240977 : Nat.Prime 2240977 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,46687]},
    .lucas {root := 3, primeFactors := [2,3,31,251]}])

theorem pr2250929 : Nat.Prime 2250929 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,140683]},
    .lucas {root := 2, primeFactors := [2,3,23447]},
    .lucas {root := 5, primeFactors := [2,19,617]}])

theorem pr2253439 : Nat.Prime 2253439 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,11,19,599]}])

theorem pr2265727 : Nat.Prime 2265727 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,17,97,229]}])

theorem pr2284501 : Nat.Prime 2284501 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,5,1523]},
    .lucas {root := 2, primeFactors := [2,761]}])

theorem pr2328047 : Nat.Prime 2328047 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,7,166289]},
    .lucas {root := 3, primeFactors := [2,19,547]}])

theorem pr2332381 : Nat.Prime 2332381 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,38873]},
    .lucas {root := 3, primeFactors := [2,43,113]}])

theorem pr2333239 : Nat.Prime 2333239 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,19,97,211]}])

theorem pr2335097 : Nat.Prime 2335097 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,291887]},
    .lucas {root := 5, primeFactors := [2,7,20849]},
    .lucas {root := 3, primeFactors := [2,1303]},
    .lucas {root := 6, primeFactors := [2,3,7,31]}])

theorem pr2352157 : Nat.Prime 2352157 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,31,6323]},
    .lucas {root := 2, primeFactors := [2,29,109]}])

theorem pr2361103 : Nat.Prime 2361103 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,393517]},
    .lucas {root := 2, primeFactors := [2,3,17,643]}])

theorem pr2363059 : Nat.Prime 2363059 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,53,2477]},
    .lucas {root := 2, primeFactors := [2,619]}])

theorem pr2424833 : Nat.Prime 2424833 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,37]}])

theorem pr2444173 : Nat.Prime 2444173 := by
  primality (cert := .witnesses [.lucas {root := 14, primeFactors := [2,3,353,577]}])

theorem pr2497423 : Nat.Prime 2497423 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,29,31,463]}])

theorem pr2503339 : Nat.Prime 2503339 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,29,14387]},
    .lucas {root := 2, primeFactors := [2,7193]},
    .lucas {root := 3, primeFactors := [2,29,31]}])

theorem pr2532823 : Nat.Prime 2532823 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,422137]},
    .lucas {root := 5, primeFactors := [2,3,11,13,41]}])

theorem pr2544469 : Nat.Prime 2544469 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,212039]},
    .lucas {root := 7, primeFactors := [2,106019]},
    .lucas {root := 2, primeFactors := [2,11,61,79]}])

theorem pr2556661 : Nat.Prime 2556661 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,42611]},
    .lucas {root := 2, primeFactors := [2,5,4261]},
    .lucas {root := 2, primeFactors := [2,3,5,71]}])

theorem pr2558473 : Nat.Prime 2558473 := by
  primality (cert := .witnesses [.lucas {root := 23, primeFactors := [2,3,7,97,157]}])

theorem pr2564621 : Nat.Prime 2564621 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,17,19,397]}])

theorem pr2571031 : Nat.Prime 2571031 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,7,11,53]}])

theorem pr2591579 : Nat.Prime 2591579 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,10709]},
    .lucas {root := 2, primeFactors := [2,2677]},
    .lucas {root := 2, primeFactors := [2,3,223]}])

theorem pr2600503 : Nat.Prime 2600503 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,163,2659]},
    .lucas {root := 2, primeFactors := [2,3,443]}])

theorem pr2604913 : Nat.Prime 2604913 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,54269]},
    .lucas {root := 2, primeFactors := [2,13567]},
    .lucas {root := 3, primeFactors := [2,3,7,17,19]}])

theorem pr2621219 : Nat.Prime 2621219 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,23,56983]},
    .lucas {root := 3, primeFactors := [2,3,9497]},
    .lucas {root := 3, primeFactors := [2,1187]},
    .lucas {root := 2, primeFactors := [2,593]}])

theorem pr2648047 : Nat.Prime 2648047 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,109,4049]},
    .lucas {root := 3, primeFactors := [2,11,23]}])

theorem pr2650807 : Nat.Prime 2650807 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,16363]},
    .lucas {root := 2, primeFactors := [2,3,101]}])

theorem pr2651137 : Nat.Prime 2651137 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,863]}])

theorem pr2660743 : Nat.Prime 2660743 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,7039]},
    .lucas {root := 3, primeFactors := [2,3,17,23]}])

theorem pr2667979 : Nat.Prime 2667979 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,43,383]}])

theorem pr2681893 : Nat.Prime 2681893 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,23,41,79]}])

theorem pr2686751 : Nat.Prime 2686751 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,5,11,977]}])

theorem pr2713673 : Nat.Prime 2713673 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,13,97,269]}])

theorem pr2716913 : Nat.Prime 2716913 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,11,43,359]}])

theorem pr2731721 : Nat.Prime 2731721 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,31,2203]},
    .lucas {root := 5, primeFactors := [2,3,367]}])

theorem pr2733259 : Nat.Prime 2733259 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,11,41413]},
    .lucas {root := 6, primeFactors := [2,3,7,17,29]}])

theorem pr2809223 : Nat.Prime 2809223 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,13,103,1049]},
    .lucas {root := 3, primeFactors := [2,131]}])

theorem pr2854561 : Nat.Prime 2854561 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,5,19,313]}])

theorem pr2884991 : Nat.Prime 2884991 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,5,288499]},
    .lucas {root := 2, primeFactors := [2,3,7,6869]},
    .lucas {root := 2, primeFactors := [2,17,101]}])

theorem pr2899649 : Nat.Prime 2899649 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,45307]},
    .lucas {root := 2, primeFactors := [2,3,839]}])

theorem pr2930507 : Nat.Prime 2930507 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,1465253]},
    .lucas {root := 2, primeFactors := [2,366313]},
    .lucas {root := 5, primeFactors := [2,3,15263]},
    .lucas {root := 5, primeFactors := [2,13,587]}])

theorem pr2966407 : Nat.Prime 2966407 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,283,1747]},
    .lucas {root := 2, primeFactors := [2,3,97]}])

theorem pr2973881 : Nat.Prime 2973881 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,7,13,19,43]}])

theorem pr2984239 : Nat.Prime 2984239 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,317,523]}])

theorem pr3001553 : Nat.Prime 3001553 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,187597]},
    .lucas {root := 6, primeFactors := [2,3,193]}])

theorem pr3001597 : Nat.Prime 3001597 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,13,71,271]}])

theorem pr3029563 : Nat.Prime 3029563 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,18701]},
    .lucas {root := 2, primeFactors := [2,5,11,17]}])

theorem pr3029623 : Nat.Prime 3029623 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,504937]},
    .lucas {root := 5, primeFactors := [2,3,7013]},
    .lucas {root := 2, primeFactors := [2,1753]},
    .lucas {root := 7, primeFactors := [2,3,73]}])

theorem pr3056077 : Nat.Prime 3056077 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,28297]},
    .lucas {root := 5, primeFactors := [2,3,131]}])

theorem pr3076757 : Nat.Prime 3076757 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,23,53,631]}])

theorem pr3105551 : Nat.Prime 3105551 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,5,7,19,467]}])

theorem pr3117223 : Nat.Prime 3117223 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,17,61,167]}])

theorem pr3143863 : Nat.Prime 3143863 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,174659]},
    .lucas {root := 2, primeFactors := [2,11,17,467]}])

theorem pr3159469 : Nat.Prime 3159469 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,13,43,157]}])

theorem pr3195461 : Nat.Prime 3195461 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,159773]},
    .lucas {root := 2, primeFactors := [2,59,677]}])

theorem pr3237461 : Nat.Prime 3237461 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,161873]},
    .lucas {root := 3, primeFactors := [2,67,151]}])

theorem pr3244379 : Nat.Prime 3244379 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,1622189]},
    .lucas {root := 2, primeFactors := [2,307,1321]},
    .lucas {root := 13, primeFactors := [2,3,5,11]}])

theorem pr3294259 : Nat.Prime 3294259 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,11,19,37,71]}])

theorem pr3304957 : Nat.Prime 3304957 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,29,9497]},
    .lucas {root := 3, primeFactors := [2,1187]},
    .lucas {root := 2, primeFactors := [2,593]}])

theorem pr3311219 : Nat.Prime 3311219 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,23,71983]},
    .lucas {root := 3, primeFactors := [2,3,31,43]}])

theorem pr3329141 : Nat.Prime 3329141 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,166457]},
    .lucas {root := 3, primeFactors := [2,20807]},
    .lucas {root := 5, primeFactors := [2,101,103]}])

theorem pr3369991 : Nat.Prime 3369991 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,13,8641]},
    .lucas {root := 17, primeFactors := [2,3,5]}])

theorem pr3379633 : Nat.Prime 3379633 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,181,389]}])

theorem pr3398671 : Nat.Prime 3398671 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,5,11,3433]},
    .lucas {root := 5, primeFactors := [2,3,11,13]}])

theorem pr3401927 : Nat.Prime 3401927 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,11,239,647]}])

theorem pr3436423 : Nat.Prime 3436423 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,11,52067]},
    .lucas {root := 2, primeFactors := [2,7,3719]},
    .lucas {root := 7, primeFactors := [2,11,13]}])

theorem pr3447233 : Nat.Prime 3447233 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,61,883]}])

theorem pr3478939 : Nat.Prime 3478939 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,19,30517]},
    .lucas {root := 2, primeFactors := [2,3,2543]},
    .lucas {root := 5, primeFactors := [2,31,41]}])

theorem pr3517279 : Nat.Prime 3517279 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,586213]},
    .lucas {root := 2, primeFactors := [2,3,11,4441]},
    .lucas {root := 21, primeFactors := [2,3,5,37]}])

theorem pr3558691 : Nat.Prime 3558691 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,39541]},
    .lucas {root := 2, primeFactors := [2,3,5,659]}])

theorem pr3566273 : Nat.Prime 3566273 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,103,541]}])

theorem pr3616369 : Nat.Prime 3616369 := by
  primality (cert := .witnesses [.lucas {root := 34, primeFactors := [2,3,7,47,229]}])

theorem pr3628967 : Nat.Prime 3628967 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,11,164953]},
    .lucas {root := 5, primeFactors := [2,3,29,79]}])

theorem pr3645571 : Nat.Prime 3645571 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,137,887]}])

theorem pr3655709 : Nat.Prime 3655709 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,137,953]}])

theorem pr3665759 : Nat.Prime 3665759 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,79,23201]},
    .lucas {root := 3, primeFactors := [2,5,29]}])

theorem pr3687163 : Nat.Prime 3687163 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,614527]},
    .lucas {root := 3, primeFactors := [2,3,11,9311]},
    .lucas {root := 7, primeFactors := [2,5,7,19]}])

theorem pr3699893 : Nat.Prime 3699893 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,43,439]}])

theorem pr3718901 : Nat.Prime 3718901 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,37189]},
    .lucas {root := 2, primeFactors := [2,3,1033]},
    .lucas {root := 5, primeFactors := [2,3,43]}])

theorem pr3723029 : Nat.Prime 3723029 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,263,3539]},
    .lucas {root := 2, primeFactors := [2,29,61]}])

theorem pr3733531 : Nat.Prime 3733531 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,97,1283]},
    .lucas {root := 2, primeFactors := [2,641]}])

theorem pr3763709 : Nat.Prime 3763709 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13,72379]},
    .lucas {root := 2, primeFactors := [2,3,4021]},
    .lucas {root := 2, primeFactors := [2,3,5,67]}])

theorem pr3767021 : Nat.Prime 3767021 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,188351]},
    .lucas {root := 7, primeFactors := [2,5,3767]},
    .lucas {root := 5, primeFactors := [2,7,269]}])

theorem pr3843571 : Nat.Prime 3843571 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,128119]},
    .lucas {root := 3, primeFactors := [2,3,131,163]}])

theorem pr3881431 : Nat.Prime 3881431 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,7,61,101]}])

theorem pr3889807 : Nat.Prime 3889807 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,23,71,397]}])

theorem pr3936437 : Nat.Prime 3936437 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,140587]},
    .lucas {root := 2, primeFactors := [2,3,23431]},
    .lucas {root := 3, primeFactors := [2,3,5,11,71]}])

theorem pr4006481 : Nat.Prime 4006481 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,61,821]}])

theorem pr4027763 : Nat.Prime 4027763 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,823,2447]},
    .lucas {root := 5, primeFactors := [2,1223]},
    .lucas {root := 5, primeFactors := [2,13,47]}])

theorem pr4039181 : Nat.Prime 4039181 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,47,4297]},
    .lucas {root := 5, primeFactors := [2,3,179]}])

theorem pr4050589 : Nat.Prime 4050589 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,227,1487]},
    .lucas {root := 5, primeFactors := [2,743]}])

theorem pr4080137 : Nat.Prime 4080137 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,17,19,1579]},
    .lucas {root := 3, primeFactors := [2,3,263]}])

theorem pr4086529 : Nat.Prime 4086529 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,17,313]}])

theorem pr4105319 : Nat.Prime 4105319 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,7,163,257]}])

theorem pr4133209 : Nat.Prime 4133209 := by
  primality (cert := .witnesses [.lucas {root := 14, primeFactors := [2,3,172217]},
    .lucas {root := 3, primeFactors := [2,11,19,103]}])

theorem pr4137671 : Nat.Prime 4137671 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,5,59,7013]},
    .lucas {root := 2, primeFactors := [2,1753]},
    .lucas {root := 7, primeFactors := [2,3,73]}])

theorem pr4174273 : Nat.Prime 4174273 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,7247]},
    .lucas {root := 5, primeFactors := [2,3623]},
    .lucas {root := 5, primeFactors := [2,1811]},
    .lucas {root := 6, primeFactors := [2,5,181]}])

theorem pr4187531 : Nat.Prime 4187531 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,53,7901]},
    .lucas {root := 2, primeFactors := [2,5,79]}])

theorem pr4228739 : Nat.Prime 4228739 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,2114369]},
    .lucas {root := 3, primeFactors := [2,33037]},
    .lucas {root := 2, primeFactors := [2,3,2753]},
    .lucas {root := 3, primeFactors := [2,43]}])

theorem pr4273427 : Nat.Prime 4273427 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,17,37,43,79]}])

theorem pr4302097 : Nat.Prime 4302097 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,89627]},
    .lucas {root := 2, primeFactors := [2,41,1093]},
    .lucas {root := 5, primeFactors := [2,3,7,13]}])

theorem pr4344253 : Nat.Prime 4344253 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,11,32911]},
    .lucas {root := 3, primeFactors := [2,3,5,1097]},
    .lucas {root := 3, primeFactors := [2,137]}])

theorem pr4402193 : Nat.Prime 4402193 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,73,3769]},
    .lucas {root := 7, primeFactors := [2,3,157]}])

theorem pr4444823 : Nat.Prime 4444823 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,19,116969]},
    .lucas {root := 3, primeFactors := [2,14621]},
    .lucas {root := 2, primeFactors := [2,5,17,43]}])

theorem pr4465259 : Nat.Prime 4465259 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,313,1019]}])

theorem pr4468741 : Nat.Prime 4468741 := by
  primality (cert := .witnesses [.lucas {root := 14, primeFactors := [2,3,5,71,1049]},
    .lucas {root := 3, primeFactors := [2,131]}])

theorem pr4582307 : Nat.Prime 4582307 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,19,120587]},
    .lucas {root := 2, primeFactors := [2,60293]},
    .lucas {root := 2, primeFactors := [2,15073]},
    .lucas {root := 5, primeFactors := [2,3,157]}])

theorem pr4666691 : Nat.Prime 4666691 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,7,163,409]}])

theorem pr4716827 : Nat.Prime 4716827 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,19,47,139]}])

theorem pr4724233 : Nat.Prime 4724233 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,17,11579]},
    .lucas {root := 2, primeFactors := [2,7,827]}])

theorem pr4730071 : Nat.Prime 4730071 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,157669]},
    .lucas {root := 10, primeFactors := [2,3,7,1877]},
    .lucas {root := 2, primeFactors := [2,7,67]}])

theorem pr4768913 : Nat.Prime 4768913 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,23,12959]},
    .lucas {root := 7, primeFactors := [2,11,19,31]}])

theorem pr4773529 : Nat.Prime 4773529 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,167,397]}])

theorem pr4800487 : Nat.Prime 4800487 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,29,47,587]}])

theorem pr4807079 : Nat.Prime 4807079 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,809,2971]},
    .lucas {root := 10, primeFactors := [2,3,5,11]}])

theorem pr4808491 : Nat.Prime 4808491 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,29,5527]},
    .lucas {root := 5, primeFactors := [2,3,307]}])

theorem pr4814363 : Nat.Prime 4814363 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,31,11093]},
    .lucas {root := 2, primeFactors := [2,47,59]}])

theorem pr4861313 : Nat.Prime 4861313 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,163,233]}])

theorem pr4864553 : Nat.Prime 4864553 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,11,53,149]}])

theorem pr4868309 : Nat.Prime 4868309 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,1217077]},
    .lucas {root := 2, primeFactors := [2,3,7,14489]},
    .lucas {root := 3, primeFactors := [2,1811]},
    .lucas {root := 6, primeFactors := [2,5,181]}])

theorem pr4871641 : Nat.Prime 4871641 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,5,40597]},
    .lucas {root := 2, primeFactors := [2,3,17,199]}])

theorem pr4968289 : Nat.Prime 4968289 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,13,1327]},
    .lucas {root := 3, primeFactors := [2,3,13,17]}])

theorem pr5009581 : Nat.Prime 5009581 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,9277]},
    .lucas {root := 5, primeFactors := [2,3,773]}])

theorem pr5059799 : Nat.Prime 5059799 := by
  primality (cert := .witnesses [.lucas {root := 19, primeFactors := [2,2529899]},
    .lucas {root := 6, primeFactors := [2,7,157,1151]},
    .lucas {root := 17, primeFactors := [2,5,23]}])

theorem pr5107307 : Nat.Prime 5107307 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,29,173,509]}])

theorem pr5110459 : Nat.Prime 5110459 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,61,13963]},
    .lucas {root := 3, primeFactors := [2,3,13,179]}])

theorem pr5127553 : Nat.Prime 5127553 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,4451]},
    .lucas {root := 2, primeFactors := [2,5,89]}])

theorem pr5136311 : Nat.Prime 5136311 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,5,513631]},
    .lucas {root := 3, primeFactors := [2,3,5,13,439]}])

theorem pr5140381 : Nat.Prime 5140381 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,7,12239]},
    .lucas {root := 13, primeFactors := [2,29,211]}])

theorem pr5153437 : Nat.Prime 5153437 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,47717]},
    .lucas {root := 2, primeFactors := [2,79,151]}])

theorem pr5159159 : Nat.Prime 5159159 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,29,88951]},
    .lucas {root := 3, primeFactors := [2,3,5,593]}])

theorem pr5297639 : Nat.Prime 5297639 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,1453,1823]},
    .lucas {root := 2, primeFactors := [2,3,11]},
    .lucas {root := 5, primeFactors := [2,911]}])

theorem pr5333021 : Nat.Prime 5333021 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,7,11,3463]},
    .lucas {root := 3, primeFactors := [2,3,577]}])

theorem pr5349989 : Nat.Prime 5349989 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,191071]},
    .lucas {root := 11, primeFactors := [2,3,5,11,193]}])

theorem pr5355947 : Nat.Prime 5355947 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,2677973]},
    .lucas {root := 2, primeFactors := [2,11,503]}])

theorem pr5361353 : Nat.Prime 5361353 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,71,9439]},
    .lucas {root := 22, primeFactors := [2,3,11,13]}])

theorem pr5398381 : Nat.Prime 5398381 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,13,769]}])

theorem pr5511547 : Nat.Prime 5511547 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,127,2411]},
    .lucas {root := 6, primeFactors := [2,5,241]}])

theorem pr5557169 : Nat.Prime 5557169 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,23,15101]},
    .lucas {root := 2, primeFactors := [2,5,151]}])

theorem pr5578151 : Nat.Prime 5578151 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,5,29,3847]},
    .lucas {root := 5, primeFactors := [2,3,641]}])

theorem pr5629847 : Nat.Prime 5629847 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,37,76079]},
    .lucas {root := 11, primeFactors := [2,38039]},
    .lucas {root := 7, primeFactors := [2,7,11,13,19]}])

theorem pr5672633 : Nat.Prime 5672633 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,29,499]}])

theorem pr5726293 : Nat.Prime 5726293 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,11,13,47,71]}])

theorem pr5736011 : Nat.Prime 5736011 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,7,81943]},
    .lucas {root := 5, primeFactors := [2,3,7,1951]},
    .lucas {root := 3, primeFactors := [2,3,5,13]}])

theorem pr5745599 : Nat.Prime 5745599 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,113,25423]},
    .lucas {root := 3, primeFactors := [2,3,19,223]}])

theorem pr5748557 : Nat.Prime 5748557 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,130649]},
    .lucas {root := 3, primeFactors := [2,7,2333]},
    .lucas {root := 2, primeFactors := [2,11,53]}])

theorem pr5779441 : Nat.Prime 5779441 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,23,349]}])

theorem pr5789779 : Nat.Prime 5789779 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,43,22441]},
    .lucas {root := 14, primeFactors := [2,3,5,11,17]}])

theorem pr5849813 : Nat.Prime 5849813 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,109,13417]},
    .lucas {root := 5, primeFactors := [2,3,13,43]}])

theorem pr5892791 : Nat.Prime 5892791 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,5,31,19009]},
    .lucas {root := 23, primeFactors := [2,3,11]}])

theorem pr6016973 : Nat.Prime 6016973 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13,251,461]}])

theorem pr6019193 : Nat.Prime 6019193 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,23,32713]},
    .lucas {root := 5, primeFactors := [2,3,29,47]}])

theorem pr6038129 : Nat.Prime 6038129 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,17,79,281]}])

theorem pr6076417 : Nat.Prime 6076417 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,23,43]}])

theorem pr6083087 : Nat.Prime 6083087 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,23,132241]},
    .lucas {root := 11, primeFactors := [2,3,5,19,29]}])

theorem pr6092767 : Nat.Prime 6092767 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,17,6637]},
    .lucas {root := 2, primeFactors := [2,3,7,79]}])

theorem pr6126709 : Nat.Prime 6126709 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,7,72937]},
    .lucas {root := 5, primeFactors := [2,3,1013]}])

theorem pr6140653 : Nat.Prime 6140653 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,41,1783]},
    .lucas {root := 10, primeFactors := [2,3,11]}])

theorem pr6168023 : Nat.Prime 6168023 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,7,62939]},
    .lucas {root := 2, primeFactors := [2,31469]},
    .lucas {root := 2, primeFactors := [2,7867]},
    .lucas {root := 3, primeFactors := [2,3,19,23]}])

theorem pr6381467 : Nat.Prime 6381467 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,7,13,5009]},
    .lucas {root := 3, primeFactors := [2,313]}])

theorem pr6467693 : Nat.Prime 6467693 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,7,11,23,83]}])

theorem pr6486101 : Nat.Prime 6486101 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,37,1753]},
    .lucas {root := 7, primeFactors := [2,3,73]}])

theorem pr6490699 : Nat.Prime 6490699 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,53,20411]},
    .lucas {root := 6, primeFactors := [2,5,13,157]}])

theorem pr6500231 : Nat.Prime 6500231 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,5,11,59093]},
    .lucas {root := 3, primeFactors := [2,11,17,79]}])

theorem pr6510883 : Nat.Prime 6510883 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,19,41,199]}])

theorem pr6603617 : Nat.Prime 6603617 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,17,61,199]}])

theorem pr6644147 : Nat.Prime 6644147 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3322073]},
    .lucas {root := 3, primeFactors := [2,13,17,1879]},
    .lucas {root := 6, primeFactors := [2,3,313]}])

theorem pr6655547 : Nat.Prime 6655547 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3327773]},
    .lucas {root := 2, primeFactors := [2,7,157,757]}])

theorem pr6667393 : Nat.Prime 6667393 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,97,179]}])

theorem pr6669197 : Nat.Prime 6669197 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,643,2593]},
    .lucas {root := 7, primeFactors := [2,3]}])

theorem pr6697381 : Nat.Prime 6697381 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,111623]},
    .lucas {root := 5, primeFactors := [2,7,17,67]}])

theorem pr6846989 : Nat.Prime 6846989 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,17,5923]},
    .lucas {root := 2, primeFactors := [2,3,7,47]}])

theorem pr6994711 : Nat.Prime 6994711 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,77719]},
    .lucas {root := 6, primeFactors := [2,3,12953]},
    .lucas {root := 3, primeFactors := [2,1619]},
    .lucas {root := 2, primeFactors := [2,809]}])

theorem pr7083943 : Nat.Prime 7083943 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,1180657]},
    .lucas {root := 5, primeFactors := [2,3,911]}])

theorem pr7127797 : Nat.Prime 7127797 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,13,45691]},
    .lucas {root := 7, primeFactors := [2,3,5,1523]},
    .lucas {root := 2, primeFactors := [2,761]}])

theorem pr7201697 : Nat.Prime 7201697 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,67,3359]},
    .lucas {root := 11, primeFactors := [2,23,73]}])

theorem pr7431961 : Nat.Prime 7431961 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,61933]},
    .lucas {root := 5, primeFactors := [2,3,13,397]}])

theorem pr7477741 : Nat.Prime 7477741 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,41543]},
    .lucas {root := 5, primeFactors := [2,20771]},
    .lucas {root := 2, primeFactors := [2,5,31,67]}])

theorem pr7622731 : Nat.Prime 7622731 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,84697]},
    .lucas {root := 11, primeFactors := [2,3,3529]},
    .lucas {root := 17, primeFactors := [2,3,7]}])

theorem pr8163833 : Nat.Prime 8163833 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,179,5701]},
    .lucas {root := 2, primeFactors := [2,3,5,19]}])

theorem pr9221683 : Nat.Prime 9221683 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,47,53,617]}])

theorem pr9230987 : Nat.Prime 9230987 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,41,112573]},
    .lucas {root := 2, primeFactors := [2,3,53,59]}])

theorem pr9234971 : Nat.Prime 9234971 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,71,13007]},
    .lucas {root := 5, primeFactors := [2,7,929]}])

theorem pr9237121 : Nat.Prime 9237121 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,17,283]}])

theorem pr9237377 : Nat.Prime 9237377 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,72167]},
    .lucas {root := 5, primeFactors := [2,36083]},
    .lucas {root := 2, primeFactors := [2,18041]},
    .lucas {root := 3, primeFactors := [2,5,11,41]}])

theorem pr9239743 : Nat.Prime 9239743 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,513319]},
    .lucas {root := 3, primeFactors := [2,3,13,6581]},
    .lucas {root := 14, primeFactors := [2,5,7,47]}])

theorem pr9252413 : Nat.Prime 9252413 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13,13687]},
    .lucas {root := 3, primeFactors := [2,3,2281]},
    .lucas {root := 7, primeFactors := [2,3,5,19]}])

theorem pr9257491 : Nat.Prime 9257491 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,11,1039]},
    .lucas {root := 3, primeFactors := [2,3,173]}])

theorem pr9262171 : Nat.Prime 9262171 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,102913]},
    .lucas {root := 5, primeFactors := [2,3,67]}])

theorem pr9275561 : Nat.Prime 9275561 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,7,157,211]}])

theorem pr9277511 : Nat.Prime 9277511 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,5,11,19,23,193]}])

theorem pr9279793 : Nat.Prime 9279793 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,21481]},
    .lucas {root := 13, primeFactors := [2,3,5,179]}])

theorem pr9291343 : Nat.Prime 9291343 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,19,149,547]}])

theorem pr9302753 : Nat.Prime 9302753 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,290711]},
    .lucas {root := 7, primeFactors := [2,5,7,4153]},
    .lucas {root := 5, primeFactors := [2,3,173]}])

theorem pr9319789 : Nat.Prime 9319789 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,29,79,113]}])

theorem pr9320851 : Nat.Prime 9320851 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,5,7,11,269]}])

theorem pr9327863 : Nat.Prime 9327863 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,4663931]},
    .lucas {root := 2, primeFactors := [2,5,19,24547]},
    .lucas {root := 2, primeFactors := [2,3,4091]},
    .lucas {root := 2, primeFactors := [2,5,409]}])

theorem pr9342133 : Nat.Prime 9342133 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,778511]},
    .lucas {root := 13, primeFactors := [2,5,127,613]}])

theorem pr9353173 : Nat.Prime 9353173 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,839,929]}])

theorem pr9429131 : Nat.Prime 9429131 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,19,49627]},
    .lucas {root := 3, primeFactors := [2,3,919]}])

theorem pr9444541 : Nat.Prime 9444541 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,7,113,199]}])

theorem pr9447241 : Nat.Prime 9447241 := by
  primality (cert := .witnesses [.lucas {root := 14, primeFactors := [2,3,5,11,17,421]}])

theorem pr9459727 : Nat.Prime 9459727 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,103,15307]},
    .lucas {root := 3, primeFactors := [2,3,2551]},
    .lucas {root := 6, primeFactors := [2,3,5,17]}])

theorem pr9466657 : Nat.Prime 9466657 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,31,3181]},
    .lucas {root := 7, primeFactors := [2,3,5,53]}])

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

theorem pr20748105457 : Nat.Prime 20748105457 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,13,33250169]},
    .lucas {root := 3, primeFactors := [2,7,281,2113]},
    .lucas {root := 5, primeFactors := [2,3,11]}])

theorem pr20748193127 : Nat.Prime 20748193127 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,53,195737671]},
    .lucas {root := 3, primeFactors := [2,3,5,457,4759]},
    .lucas {root := 3, primeFactors := [2,3,13,61]}])

theorem pr20756130379 : Nat.Prime 20756130379 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,3459355063]},
    .lucas {root := 3, primeFactors := [2,3,89,6478193]},
    .lucas {root := 3, primeFactors := [2,7,8263]},
    .lucas {root := 3, primeFactors := [2,3,17]}])

theorem pr20765812649 : Nat.Prime 20765812649 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,7,370818083]},
    .lucas {root := 2, primeFactors := [2,185409041]},
    .lucas {root := 3, primeFactors := [2,5,347,6679]},
    .lucas {root := 7, primeFactors := [2,3,7,53]}])

theorem pr20767135159 : Nat.Prime 20767135159 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,7,11,4994501]},
    .lucas {root := 2, primeFactors := [2,5,7,1427]},
    .lucas {root := 2, primeFactors := [2,23,31]}])

theorem pr20768782157 : Nat.Prime 20768782157 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,17,305423267]},
    .lucas {root := 2, primeFactors := [2,619,246707]},
    .lucas {root := 2, primeFactors := [2,293,421]}])

theorem pr20772893569 : Nat.Prime 20772893569 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,3,7,157,49223]},
    .lucas {root := 5, primeFactors := [2,24611]},
    .lucas {root := 13, primeFactors := [2,5,23,107]}])

theorem pr20800858387 : Nat.Prime 20800858387 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,11,643,1429]},
    .lucas {root := 6, primeFactors := [2,3,7,17]}])

theorem pr20808789929 : Nat.Prime 20808789929 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,31,3581,23431]},
    .lucas {root := 2, primeFactors := [2,5,179]},
    .lucas {root := 3, primeFactors := [2,3,5,11,71]}])

theorem pr20810351399 : Nat.Prime 20810351399 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,31,47,1181,6047]},
    .lucas {root := 7, primeFactors := [2,5,59]},
    .lucas {root := 5, primeFactors := [2,3023]},
    .lucas {root := 5, primeFactors := [2,1511]},
    .lucas {root := 11, primeFactors := [2,5,151]}])

theorem pr20811605957 : Nat.Prime 20811605957 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,59,88184771]},
    .lucas {root := 6, primeFactors := [2,5,31,284467]},
    .lucas {root := 2, primeFactors := [2,3,7,13,521]}])

theorem pr20814798919 : Nat.Prime 20814798919 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,59,101,582167]},
    .lucas {root := 5, primeFactors := [2,13,22391]},
    .lucas {root := 13, primeFactors := [2,5,2239]},
    .lucas {root := 3, primeFactors := [2,3,373]}])

theorem pr20816668667 : Nat.Prime 20816668667 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,41,8941,28393]},
    .lucas {root := 6, primeFactors := [2,3,5,149]},
    .lucas {root := 15, primeFactors := [2,3,7,13]}])

theorem pr20820138487 : Nat.Prime 20820138487 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,83,5972501]},
    .lucas {root := 2, primeFactors := [2,5,2389]},
    .lucas {root := 2, primeFactors := [2,3,199]}])

theorem pr20825854789 : Nat.Prime 20825854789 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,8369,207371]},
    .lucas {root := 3, primeFactors := [2,523]},
    .lucas {root := 2, primeFactors := [2,5,89,233]}])

theorem pr20836943177 : Nat.Prime 20836943177 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,7,372088271]},
    .lucas {root := 7, primeFactors := [2,5,29,1283063]},
    .lucas {root := 5, primeFactors := [2,11,58321]},
    .lucas {root := 11, primeFactors := [2,3,5]}])

theorem pr20845444127 : Nat.Prime 20845444127 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,13,801747851]},
    .lucas {root := 2, primeFactors := [2,5,16034957]},
    .lucas {root := 2, primeFactors := [2,7,23,3557]},
    .lucas {root := 2, primeFactors := [2,7,127]}])

theorem pr20845688249 : Nat.Prime 20845688249 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,11,33840403]},
    .lucas {root := 3, primeFactors := [2,3,5640067]},
    .lucas {root := 2, primeFactors := [2,3,431,727]}])

theorem pr20854541479 : Nat.Prime 20854541479 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,17,1777,115057]},
    .lucas {root := 5, primeFactors := [2,3,37]},
    .lucas {root := 5, primeFactors := [2,3,17,47]}])

theorem pr20858690899 : Nat.Prime 20858690899 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,47,79,461,677]}])

theorem pr20860118309 : Nat.Prime 20860118309 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,6197,841541]},
    .lucas {root := 2, primeFactors := [2,1549]},
    .lucas {root := 2, primeFactors := [2,3,43]},
    .lucas {root := 2, primeFactors := [2,5,7,6011]},
    .lucas {root := 2, primeFactors := [2,5,601]}])

theorem pr20860952659 : Nat.Prime 20860952659 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,13,1259,30347]},
    .lucas {root := 2, primeFactors := [2,17,37]},
    .lucas {root := 2, primeFactors := [2,15173]},
    .lucas {root := 2, primeFactors := [2,3793]},
    .lucas {root := 5, primeFactors := [2,3,79]}])

theorem pr20862034579 : Nat.Prime 20862034579 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,11,15051973]},
    .lucas {root := 2, primeFactors := [2,3,13,96487]},
    .lucas {root := 3, primeFactors := [2,3,13,1237]},
    .lucas {root := 2, primeFactors := [2,3,103]}])

theorem pr20873078857 : Nat.Prime 20873078857 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,7,17,113,21559]},
    .lucas {root := 15, primeFactors := [2,3,3593]},
    .lucas {root := 3, primeFactors := [2,449]}])

theorem pr20880867859 : Nat.Prime 20880867859 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,701,4964543]},
    .lucas {root := 5, primeFactors := [2,11,113,1997]},
    .lucas {root := 2, primeFactors := [2,499]}])

theorem pr20882007007 : Nat.Prime 20882007007 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,497190643]},
    .lucas {root := 5, primeFactors := [2,3,13,1307,4877]},
    .lucas {root := 2, primeFactors := [2,653]},
    .lucas {root := 2, primeFactors := [2,23,53]}])

theorem pr20896314007 : Nat.Prime 20896314007 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,13723,253787]},
    .lucas {root := 2, primeFactors := [2,3,2287]},
    .lucas {root := 19, primeFactors := [2,3,127]},
    .lucas {root := 2, primeFactors := [2,13,43,227]}])

theorem pr20897939407 : Nat.Prime 20897939407 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,3482989901]},
    .lucas {root := 2, primeFactors := [2,5,13,29,92387]},
    .lucas {root := 2, primeFactors := [2,7,6599]},
    .lucas {root := 13, primeFactors := [2,3299]},
    .lucas {root := 2, primeFactors := [2,17,97]}])

theorem pr20915427899 : Nat.Prime 20915427899 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,251,1091,38189]},
    .lucas {root := 2, primeFactors := [2,5,109]},
    .lucas {root := 2, primeFactors := [2,9547]},
    .lucas {root := 2, primeFactors := [2,3,37,43]}])

theorem pr20915522387 : Nat.Prime 20915522387 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,1543,616141]},
    .lucas {root := 5, primeFactors := [2,3,257]},
    .lucas {root := 10, primeFactors := [2,3,5,7,163]}])

theorem pr20924610677 : Nat.Prime 20924610677 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5231152669]},
    .lucas {root := 6, primeFactors := [2,3,7,6367,9781]},
    .lucas {root := 3, primeFactors := [2,3,1061]},
    .lucas {root := 2, primeFactors := [2,5,53]},
    .lucas {root := 6, primeFactors := [2,3,5,163]}])

theorem pr20929602587 : Nat.Prime 20929602587 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,29,53,89,113,677]}])

theorem pr20933272067 : Nat.Prime 20933272067 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,163,179,7321]},
    .lucas {root := 7, primeFactors := [2,3,5,61]}])

theorem pr20938433209 : Nat.Prime 20938433209 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,3,7,11,131,86491]},
    .lucas {root := 2, primeFactors := [2,3,5,31]}])

theorem pr20938710269 : Nat.Prime 20938710269 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,29,25786589]},
    .lucas {root := 2, primeFactors := [2,23,127,2207]},
    .lucas {root := 5, primeFactors := [2,1103]},
    .lucas {root := 5, primeFactors := [2,19,29]}])

theorem pr20950749709 : Nat.Prime 20950749709 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,7,249413687]},
    .lucas {root := 5, primeFactors := [2,691,180473]},
    .lucas {root := 3, primeFactors := [2,17,1327]},
    .lucas {root := 3, primeFactors := [2,3,13,17]}])

theorem pr20958421717 : Nat.Prime 20958421717 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,2251,258631]},
    .lucas {root := 7, primeFactors := [2,3,5]},
    .lucas {root := 6, primeFactors := [2,3,5,37,233]}])

theorem pr20960312507 : Nat.Prime 20960312507 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,59,401,63281]},
    .lucas {root := 6, primeFactors := [2,5,7,113]}])

theorem pr20964261757 : Nat.Prime 20964261757 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,17,102765989]},
    .lucas {root := 2, primeFactors := [2,13,199,9931]},
    .lucas {root := 10, primeFactors := [2,3,5,331]}])

theorem pr20964810637 : Nat.Prime 20964810637 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,7,11,2521021]},
    .lucas {root := 6, primeFactors := [2,3,5,42017]},
    .lucas {root := 3, primeFactors := [2,13,101]}])

theorem pr20969570087 : Nat.Prime 20969570087 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,67,2657,58897]},
    .lucas {root := 3, primeFactors := [2,83]},
    .lucas {root := 5, primeFactors := [2,3,409]}])

theorem pr20969999537 : Nat.Prime 20969999537 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,643,2038297]},
    .lucas {root := 10, primeFactors := [2,3,13,47,139]}])

theorem pr20983772119 : Nat.Prime 20983772119 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,683,5120491]},
    .lucas {root := 2, primeFactors := [2,3,5,23,41,181]}])

theorem pr20989482967 : Nat.Prime 20989482967 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,223,1743023]},
    .lucas {root := 5, primeFactors := [2,19,45869]},
    .lucas {root := 2, primeFactors := [2,11467]},
    .lucas {root := 5, primeFactors := [2,3,7,13]}])

theorem pr20992076317 : Nat.Prime 20992076317 := by
  primality (cert := .witnesses [.lucas {root := 14, primeFactors := [2,3,64790359]},
    .lucas {root := 3, primeFactors := [2,3,113,95561]},
    .lucas {root := 3, primeFactors := [2,5,2389]},
    .lucas {root := 2, primeFactors := [2,3,199]}])

theorem pr20995336139 : Nat.Prime 20995336139 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,1499666867]},
    .lucas {root := 2, primeFactors := [2,17,887,49727]},
    .lucas {root := 5, primeFactors := [2,23,47]}])

theorem pr20996002739 : Nat.Prime 20996002739 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,17107,613667]},
    .lucas {root := 3, primeFactors := [2,3,2851]},
    .lucas {root := 2, primeFactors := [2,3,5,19]},
    .lucas {root := 2, primeFactors := [2,17,18049]},
    .lucas {root := 13, primeFactors := [2,3,47]}])

theorem pr21020655917 : Nat.Prime 21020655917 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13,29,271,51437]},
    .lucas {root := 2, primeFactors := [2,7,11,167]}])

theorem pr21037527809 : Nat.Prime 21037527809 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,11,7470713]},
    .lucas {root := 3, primeFactors := [2,933839]},
    .lucas {root := 7, primeFactors := [2,466919]},
    .lucas {root := 13, primeFactors := [2,157,1487]},
    .lucas {root := 5, primeFactors := [2,743]}])

theorem pr21059546029 : Nat.Prime 21059546029 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,23,79,965857]},
    .lucas {root := 5, primeFactors := [2,3,10061]},
    .lucas {root := 3, primeFactors := [2,5,503]}])

theorem pr21064149559 : Nat.Prime 21064149559 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5783,202357]},
    .lucas {root := 7, primeFactors := [2,7,59]},
    .lucas {root := 2, primeFactors := [2,3,7,11,73]}])

theorem pr21065064347 : Nat.Prime 21065064347 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,241,4931,8863]},
    .lucas {root := 6, primeFactors := [2,5,17,29]},
    .lucas {root := 3, primeFactors := [2,3,7,211]}])

theorem pr21080739187 : Nat.Prime 21080739187 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,13,30029543]},
    .lucas {root := 5, primeFactors := [2,1223,12277]},
    .lucas {root := 5, primeFactors := [2,13,47]},
    .lucas {root := 2, primeFactors := [2,3,11,31]}])

theorem pr21083978249 : Nat.Prime 21083978249 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,89,941,31469]},
    .lucas {root := 2, primeFactors := [2,7867]},
    .lucas {root := 3, primeFactors := [2,3,19,23]}])

theorem pr21094372399 : Nat.Prime 21094372399 := by
  primality (cert := .witnesses [.lucas {root := 14, primeFactors := [2,3,11,23,47,295663]},
    .lucas {root := 3, primeFactors := [2,3,49277]},
    .lucas {root := 2, primeFactors := [2,97,127]}])

theorem pr21095691817 : Nat.Prime 21095691817 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,17,23,941,2389]},
    .lucas {root := 2, primeFactors := [2,3,199]}])

theorem pr21097277909 : Nat.Prime 21097277909 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,107639173]},
    .lucas {root := 2, primeFactors := [2,3,17,23,2549]},
    .lucas {root := 2, primeFactors := [2,7,13]}])

theorem pr21111703177 : Nat.Prime 21111703177 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,103,8540333]},
    .lucas {root := 2, primeFactors := [2,2135083]},
    .lucas {root := 3, primeFactors := [2,3,355847]},
    .lucas {root := 5, primeFactors := [2,181,983]}])

theorem pr21114452017 : Nat.Prime 21114452017 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,7,509,5879]},
    .lucas {root := 11, primeFactors := [2,2939]},
    .lucas {root := 2, primeFactors := [2,13,113]}])

theorem pr21128144179 : Nat.Prime 21128144179 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,31,113592173]},
    .lucas {root := 2, primeFactors := [2,2389,11887]},
    .lucas {root := 2, primeFactors := [2,3,199]},
    .lucas {root := 3, primeFactors := [2,3,7,283]}])

theorem pr21131014139 : Nat.Prime 21131014139 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13,59,13775107]},
    .lucas {root := 2, primeFactors := [2,3,397,5783]},
    .lucas {root := 7, primeFactors := [2,7,59]}])

theorem pr21131941619 : Nat.Prime 21131941619 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,29,59,6175319]},
    .lucas {root := 13, primeFactors := [2,17,29,6263]},
    .lucas {root := 5, primeFactors := [2,31,101]}])

theorem pr21135067319 : Nat.Prime 21135067319 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,17,621619627]},
    .lucas {root := 2, primeFactors := [2,3,31,71,103,457]}])

theorem pr21138774799 : Nat.Prime 21138774799 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,3523129133]},
    .lucas {root := 2, primeFactors := [2,880782283]},
    .lucas {root := 3, primeFactors := [2,3,16310783]},
    .lucas {root := 5, primeFactors := [2,8155391]},
    .lucas {root := 29, primeFactors := [2,5,815539]},
    .lucas {root := 2, primeFactors := [2,3,29,43,109]}])

theorem pr21139823069 : Nat.Prime 21139823069 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,13,17,619,5519]},
    .lucas {root := 13, primeFactors := [2,31,89]}])

theorem pr21141278107 : Nat.Prime 21141278107 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,13,971,279137]},
    .lucas {root := 3, primeFactors := [2,11,13,61]}])

theorem pr21151650739 : Nat.Prime 21151650739 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,467,521,14489]},
    .lucas {root := 3, primeFactors := [2,1811]},
    .lucas {root := 6, primeFactors := [2,5,181]}])

theorem pr21157033829 : Nat.Prime 21157033829 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,23,3539,9283]},
    .lucas {root := 2, primeFactors := [2,29,61]},
    .lucas {root := 2, primeFactors := [2,3,7,13,17]}])

theorem pr21159219967 : Nat.Prime 21159219967 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,17,717797]},
    .lucas {root := 2, primeFactors := [2,139,1291]},
    .lucas {root := 2, primeFactors := [2,3,5,43]}])

theorem pr21166173989 : Nat.Prime 21166173989 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11059,478483]},
    .lucas {root := 10, primeFactors := [2,3,19,97]},
    .lucas {root := 3, primeFactors := [2,3,17,4691]},
    .lucas {root := 2, primeFactors := [2,5,7,67]}])

theorem pr21166671047 : Nat.Prime 21166671047 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,10583335523]},
    .lucas {root := 2, primeFactors := [2,347,15249763]},
    .lucas {root := 2, primeFactors := [2,3,11,25673]},
    .lucas {root := 3, primeFactors := [2,3209]},
    .lucas {root := 3, primeFactors := [2,401]}])

theorem pr21174313799 : Nat.Prime 21174313799 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,11,41,4517,5197]},
    .lucas {root := 2, primeFactors := [2,1129]},
    .lucas {root := 11, primeFactors := [2,3,47]},
    .lucas {root := 7, primeFactors := [2,3,433]}])

theorem pr21178925177 : Nat.Prime 21178925177 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,17,541,287851]},
    .lucas {root := 10, primeFactors := [2,3,5,19,101]}])

theorem pr21182447267 : Nat.Prime 21182447267 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,953,11113561]},
    .lucas {root := 33, primeFactors := [2,3,5,30871]},
    .lucas {root := 3, primeFactors := [2,3,5,7]}])

theorem pr21185833519 : Nat.Prime 21185833519 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,1176990751]},
    .lucas {root := 6, primeFactors := [2,3,5,13,17,263]}])

theorem pr21187495009 : Nat.Prime 21187495009 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,3631,20261]},
    .lucas {root := 15, primeFactors := [2,3,5,11]},
    .lucas {root := 2, primeFactors := [2,5,1013]}])

theorem pr21197795537 : Nat.Prime 21197795537 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,31,67,637873]},
    .lucas {root := 5, primeFactors := [2,3,97,137]}])

theorem pr21199742467 : Nat.Prime 21199742467 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,504755773]},
    .lucas {root := 2, primeFactors := [2,3,17,1567,1579]},
    .lucas {root := 3, primeFactors := [2,3,29]},
    .lucas {root := 3, primeFactors := [2,3,263]}])

theorem pr21201671899 : Nat.Prime 21201671899 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,11,5851,18301]},
    .lucas {root := 2, primeFactors := [2,3,5,13]},
    .lucas {root := 6, primeFactors := [2,3,5,61]}])

theorem pr21202776827 : Nat.Prime 21202776827 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,7,11,23,5986103]},
    .lucas {root := 5, primeFactors := [2,19,8291]},
    .lucas {root := 2, primeFactors := [2,5,829]}])

theorem pr21206248207 : Nat.Prime 21206248207 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,11,13,41,211,2857]},
    .lucas {root := 11, primeFactors := [2,3,7,17]}])

theorem pr21208688909 : Nat.Prime 21208688909 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,1399,344543]},
    .lucas {root := 13, primeFactors := [2,3,233]},
    .lucas {root := 5, primeFactors := [2,11,15661]},
    .lucas {root := 2, primeFactors := [2,3,5,29]}])

theorem pr21209698217 : Nat.Prime 21209698217 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,23,29,81119]},
    .lucas {root := 11, primeFactors := [2,40559]},
    .lucas {root := 7, primeFactors := [2,7,2897]},
    .lucas {root := 3, primeFactors := [2,181]}])

theorem pr21221265139 : Nat.Prime 21221265139 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,17,208051619]},
    .lucas {root := 2, primeFactors := [2,83,1253323]},
    .lucas {root := 2, primeFactors := [2,3,7,29]}])

theorem pr21238807277 : Nat.Prime 21238807277 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,89,59659571]},
    .lucas {root := 10, primeFactors := [2,5,83,71879]},
    .lucas {root := 11, primeFactors := [2,83,433]}])

theorem pr21242669509 : Nat.Prime 21242669509 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,590074153]},
    .lucas {root := 10, primeFactors := [2,3,24586423]},
    .lucas {root := 3, primeFactors := [2,3,7,585391]},
    .lucas {root := 3, primeFactors := [2,3,5,13,19,79]}])

theorem pr21245794057 : Nat.Prime 21245794057 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,71,4156063]},
    .lucas {root := 3, primeFactors := [2,3,37,97,193]}])

theorem pr21250445897 : Nat.Prime 21250445897 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,2656305737]},
    .lucas {root := 3, primeFactors := [2,7,43,311,3547]},
    .lucas {root := 2, primeFactors := [2,3,197]}])

theorem pr21257604547 : Nat.Prime 21257604547 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,3542934091]},
    .lucas {root := 7, primeFactors := [2,3,5,118097803]},
    .lucas {root := 3, primeFactors := [2,3,29,226241]},
    .lucas {root := 3, primeFactors := [2,5,7,101]}])

theorem pr21264391717 : Nat.Prime 21264391717 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5783,306421]},
    .lucas {root := 7, primeFactors := [2,7,59]},
    .lucas {root := 2, primeFactors := [2,3,5,5107]},
    .lucas {root := 2, primeFactors := [2,3,23,37]}])

theorem pr21264841379 : Nat.Prime 21264841379 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,89,389,27919]},
    .lucas {root := 3, primeFactors := [2,3,11,47]}])

theorem pr21266074447 : Nat.Prime 21266074447 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,3544345741]},
    .lucas {root := 2, primeFactors := [2,3,5,13,431,811]}])

theorem pr21278400329 : Nat.Prime 21278400329 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,73,4139,8803]},
    .lucas {root := 2, primeFactors := [2,2069]},
    .lucas {root := 2, primeFactors := [2,11,47]},
    .lucas {root := 2, primeFactors := [2,3,163]}])

theorem pr21279409769 : Nat.Prime 21279409769 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,2659926221]},
    .lucas {root := 2, primeFactors := [2,5,7,18999473]},
    .lucas {root := 3, primeFactors := [2,17,23,3037]},
    .lucas {root := 2, primeFactors := [2,3,11,23]}])

theorem pr21282463549 : Nat.Prime 21282463549 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,53,11154331]},
    .lucas {root := 2, primeFactors := [2,3,5,11,19,593]}])

theorem pr21284761237 : Nat.Prime 21284761237 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,29,227,269441]},
    .lucas {root := 3, primeFactors := [2,5,421]}])

theorem pr21284891567 : Nat.Prime 21284891567 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,59,181,751,1327]},
    .lucas {root := 3, primeFactors := [2,3,13,17]}])

theorem pr21285119329 : Nat.Prime 21285119329 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,11,29,695047]},
    .lucas {root := 3, primeFactors := [2,3,11,10531]},
    .lucas {root := 3, primeFactors := [2,3,5,13]}])

theorem pr21292329647 : Nat.Prime 21292329647 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,7,1520880689]},
    .lucas {root := 3, primeFactors := [2,19,277,18061]},
    .lucas {root := 6, primeFactors := [2,3,5,7,43]}])

theorem pr21294862817 : Nat.Prime 21294862817 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5519,120577]},
    .lucas {root := 13, primeFactors := [2,31,89]},
    .lucas {root := 5, primeFactors := [2,3,157]}])

theorem pr21300706967 : Nat.Prime 21300706967 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,7,11,191,487,1487]},
    .lucas {root := 5, primeFactors := [2,743]}])

theorem pr21306205117 : Nat.Prime 21306205117 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,7,71,277,1433]},
    .lucas {root := 3, primeFactors := [2,179]}])

theorem pr21306762989 : Nat.Prime 21306762989 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,43,53,379,881]}])

theorem pr21311487247 : Nat.Prime 21311487247 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,23,107,206183]},
    .lucas {root := 5, primeFactors := [2,103091]},
    .lucas {root := 6, primeFactors := [2,5,13,61]}])

theorem pr21318185719 : Nat.Prime 21318185719 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,2819,46681]},
    .lucas {root := 2, primeFactors := [2,1409]},
    .lucas {root := 3, primeFactors := [2,11]},
    .lucas {root := 11, primeFactors := [2,3,5,389]}])

theorem pr21319272937 : Nat.Prime 21319272937 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,13,1752077]},
    .lucas {root := 2, primeFactors := [2,647,677]}])

theorem pr21327217277 : Nat.Prime 21327217277 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5331804319]},
    .lucas {root := 3, primeFactors := [2,3,98737117]},
    .lucas {root := 6, primeFactors := [2,3,43,179,1069]},
    .lucas {root := 6, primeFactors := [2,3,89]}])

end DC1429
