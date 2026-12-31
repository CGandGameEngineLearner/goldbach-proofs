import Mathlib
namespace DC1429

theorem pr27498700087 : Nat.Prime 27498700087 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,11,13,4813,6659]},
    .lucas {root := 2, primeFactors := [2,3,401]},
    .lucas {root := 2, primeFactors := [2,3329]},
    .lucas {root := 3, primeFactors := [2,13]}])

theorem pr27498965167 : Nat.Prime 27498965167 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,281,947,5741]},
    .lucas {root := 2, primeFactors := [2,5,7,41]}])

theorem pr27499914839 : Nat.Prime 27499914839 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,11,1249996129]},
    .lucas {root := 11, primeFactors := [2,3,17,367,2087]},
    .lucas {root := 5, primeFactors := [2,7,149]}])

theorem pr27502114147 : Nat.Prime 27502114147 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,13,3677,95891]},
    .lucas {root := 2, primeFactors := [2,919]},
    .lucas {root := 2, primeFactors := [2,5,43,223]}])

theorem pr27502289669 : Nat.Prime 27502289669 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,982224631]},
    .lucas {root := 11, primeFactors := [2,3,5,373,3251]},
    .lucas {root := 6, primeFactors := [2,5,13]}])

theorem pr27507654787 : Nat.Prime 27507654787 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,43,1579,67523]},
    .lucas {root := 3, primeFactors := [2,3,263]},
    .lucas {root := 2, primeFactors := [2,7,13,53]}])

theorem pr27515413829 : Nat.Prime 27515413829 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,3533,278147]},
    .lucas {root := 2, primeFactors := [2,883]},
    .lucas {root := 2, primeFactors := [2,11,47,269]}])

theorem pr27515428249 : Nat.Prime 27515428249 := by
  primality (cert := .witnesses [.lucas {root := 19, primeFactors := [2,3,7,11,2127043]},
    .lucas {root := 2, primeFactors := [2,3,118169]},
    .lucas {root := 3, primeFactors := [2,14771]},
    .lucas {root := 2, primeFactors := [2,5,7,211]}])

theorem pr27518130967 : Nat.Prime 27518130967 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,41,111862321]},
    .lucas {root := 11, primeFactors := [2,3,5,89,5237]},
    .lucas {root := 3, primeFactors := [2,7,11,17]}])

theorem pr27519581849 : Nat.Prime 27519581849 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,11,5003,62507]},
    .lucas {root := 2, primeFactors := [2,41,61]},
    .lucas {root := 2, primeFactors := [2,31253]},
    .lucas {root := 2, primeFactors := [2,13,601]}])

theorem pr27530043137 : Nat.Prime 27530043137 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5431,19801]},
    .lucas {root := 3, primeFactors := [2,3,5,181]},
    .lucas {root := 13, primeFactors := [2,3,5,11]}])

theorem pr27539204939 : Nat.Prime 27539204939 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,1967086067]},
    .lucas {root := 2, primeFactors := [2,11,29,727,4241]},
    .lucas {root := 3, primeFactors := [2,5,53]}])

theorem pr27544127179 : Nat.Prime 27544127179 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,97,47326679]},
    .lucas {root := 7, primeFactors := [2,7,1801,1877]},
    .lucas {root := 11, primeFactors := [2,3,5]},
    .lucas {root := 2, primeFactors := [2,7,67]}])

theorem pr27544957679 : Nat.Prime 27544957679 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,7,1967496977]},
    .lucas {root := 3, primeFactors := [2,122968561]},
    .lucas {root := 31, primeFactors := [2,3,5,11,13,3583]},
    .lucas {root := 3, primeFactors := [2,3,199]}])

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

theorem pr27721674259 : Nat.Prime 27721674259 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,29,3499,45533]},
    .lucas {root := 2, primeFactors := [2,3,11,53]},
    .lucas {root := 2, primeFactors := [2,11383]},
    .lucas {root := 5, primeFactors := [2,3,7,271]}])

theorem pr27721761929 : Nat.Prime 27721761929 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,495031463]},
    .lucas {root := 5, primeFactors := [2,247515731]},
    .lucas {root := 2, primeFactors := [2,5,7,11,321449]},
    .lucas {root := 3, primeFactors := [2,23,1747]},
    .lucas {root := 2, primeFactors := [2,3,97]}])

theorem pr27722111579 : Nat.Prime 27722111579 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,29,68281063]},
    .lucas {root := 3, primeFactors := [2,3,2969,3833]},
    .lucas {root := 3, primeFactors := [2,7,53]},
    .lucas {root := 3, primeFactors := [2,479]}])

theorem pr27722336129 : Nat.Prime 27722336129 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,359,463,1303]},
    .lucas {root := 6, primeFactors := [2,3,7,31]}])

theorem pr27722357381 : Nat.Prime 27722357381 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,139,167,211,283]}])

theorem pr27722472511 : Nat.Prime 27722472511 := by
  primality (cert := .witnesses [.lucas {root := 12, primeFactors := [2,3,5,30029,30773]},
    .lucas {root := 2, primeFactors := [2,7507]},
    .lucas {root := 2, primeFactors := [2,3,139]},
    .lucas {root := 3, primeFactors := [2,7,157]}])

theorem pr27723433211 : Nat.Prime 27723433211 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,11,269,936919]},
    .lucas {root := 6, primeFactors := [2,3,52051]},
    .lucas {root := 2, primeFactors := [2,3,5,347]}])

theorem pr27723545911 : Nat.Prime 27723545911 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,2417,127447]},
    .lucas {root := 3, primeFactors := [2,151]},
    .lucas {root := 3, primeFactors := [2,3,11,1931]},
    .lucas {root := 2, primeFactors := [2,5,193]}])

theorem pr27723759421 : Nat.Prime 27723759421 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,7,31,2129321]},
    .lucas {root := 3, primeFactors := [2,5,53233]},
    .lucas {root := 5, primeFactors := [2,3,1109]},
    .lucas {root := 2, primeFactors := [2,277]}])

theorem pr27723775589 : Nat.Prime 27723775589 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,6930943897]},
    .lucas {root := 7, primeFactors := [2,3,37,7805117]},
    .lucas {root := 2, primeFactors := [2,11,179,991]}])

theorem pr27723847079 : Nat.Prime 27723847079 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,17,815407267]},
    .lucas {root := 2, primeFactors := [2,3,233,583267]},
    .lucas {root := 2, primeFactors := [2,3,41,2371]},
    .lucas {root := 2, primeFactors := [2,3,5,79]}])

theorem pr27723870389 : Nat.Prime 27723870389 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,6930967597]},
    .lucas {root := 2, primeFactors := [2,3,7,127,649697]},
    .lucas {root := 3, primeFactors := [2,79,257]}])

theorem pr27723998759 : Nat.Prime 27723998759 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,47,294936157]},
    .lucas {root := 5, primeFactors := [2,3,8192671]},
    .lucas {root := 6, primeFactors := [2,3,5,347,787]}])

theorem pr27724253059 : Nat.Prime 27724253059 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,31333,49157]},
    .lucas {root := 5, primeFactors := [2,3,7,373]},
    .lucas {root := 2, primeFactors := [2,12289]},
    .lucas {root := 11, primeFactors := [2,3]}])

theorem pr27724304791 : Nat.Prime 27724304791 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,7,13,29,113,1033]},
    .lucas {root := 5, primeFactors := [2,3,43]}])

theorem pr27724318421 : Nat.Prime 27724318421 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,17,29,103,27299]},
    .lucas {root := 2, primeFactors := [2,13649]},
    .lucas {root := 3, primeFactors := [2,853]}])

theorem pr27724330411 : Nat.Prime 27724330411 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,7,23,43,131,1019]}])

theorem pr27724512251 : Nat.Prime 27724512251 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,157,706357]},
    .lucas {root := 2, primeFactors := [2,3,7,2803]},
    .lucas {root := 2, primeFactors := [2,3,467]}])

theorem pr27724595999 : Nat.Prime 27724595999 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,11,163,1823,4241]},
    .lucas {root := 5, primeFactors := [2,911]},
    .lucas {root := 3, primeFactors := [2,5,53]}])

theorem pr27724805299 : Nat.Prime 27724805299 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,31,6379,7789]},
    .lucas {root := 2, primeFactors := [2,3,1063]},
    .lucas {root := 3, primeFactors := [2,3,59]},
    .lucas {root := 2, primeFactors := [2,3,11,59]}])

theorem pr27724922429 : Nat.Prime 27724922429 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,263,1709,2203]},
    .lucas {root := 3, primeFactors := [2,7,61]},
    .lucas {root := 5, primeFactors := [2,3,367]}])

theorem pr27725037731 : Nat.Prime 27725037731 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,13,167,1277063]},
    .lucas {root := 5, primeFactors := [2,73,8747]},
    .lucas {root := 2, primeFactors := [2,4373]},
    .lucas {root := 2, primeFactors := [2,1093]},
    .lucas {root := 5, primeFactors := [2,3,7,13]}])

theorem pr27725243701 : Nat.Prime 27725243701 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,7,11,31,5531]},
    .lucas {root := 10, primeFactors := [2,5,7,79]}])

theorem pr27725257979 : Nat.Prime 27725257979 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,9137,137927]},
    .lucas {root := 3, primeFactors := [2,571]},
    .lucas {root := 5, primeFactors := [2,68963]},
    .lucas {root := 2, primeFactors := [2,29,41]}])

theorem pr27725267299 : Nat.Prime 27725267299 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,64303,71861]},
    .lucas {root := 6, primeFactors := [2,3,7,1531]},
    .lucas {root := 2, primeFactors := [2,3,5,17]},
    .lucas {root := 7, primeFactors := [2,5,3593]},
    .lucas {root := 3, primeFactors := [2,449]}])

theorem pr27725410379 : Nat.Prime 27725410379 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13862705189]},
    .lucas {root := 2, primeFactors := [2,139,24932923]},
    .lucas {root := 2, primeFactors := [2,3,7,593641]},
    .lucas {root := 7, primeFactors := [2,3,5,17,97]}])

theorem pr27725446699 : Nat.Prime 27725446699 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,4620907783]},
    .lucas {root := 3, primeFactors := [2,3,23,11161613]},
    .lucas {root := 2, primeFactors := [2,7,11,31,167]}])

theorem pr27725580031 : Nat.Prime 27725580031 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,12569,73529]},
    .lucas {root := 3, primeFactors := [2,1571]},
    .lucas {root := 2, primeFactors := [2,5,157]},
    .lucas {root := 3, primeFactors := [2,7,13,101]}])

theorem pr27725646691 : Nat.Prime 27725646691 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,7,2089,21067]},
    .lucas {root := 7, primeFactors := [2,3,29]},
    .lucas {root := 2, primeFactors := [2,3,3511]},
    .lucas {root := 7, primeFactors := [2,3,5,13]}])

theorem pr27737044921 : Nat.Prime 27737044921 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,13,1975573]},
    .lucas {root := 2, primeFactors := [2,3,54877]},
    .lucas {root := 2, primeFactors := [2,3,17,269]}])

theorem pr27737675149 : Nat.Prime 27737675149 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,23,79,16103]},
    .lucas {root := 5, primeFactors := [2,83,97]}])

theorem pr27745131829 : Nat.Prime 27745131829 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,1021,2264539]},
    .lucas {root := 2, primeFactors := [2,3,59,6397]},
    .lucas {root := 2, primeFactors := [2,3,13,41]}])

theorem pr27746091959 : Nat.Prime 27746091959 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,13,1291,826613]},
    .lucas {root := 2, primeFactors := [2,3,5,43]},
    .lucas {root := 2, primeFactors := [2,197,1049]},
    .lucas {root := 3, primeFactors := [2,131]}])

theorem pr27748733759 : Nat.Prime 27748733759 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,13874366879]},
    .lucas {root := 7, primeFactors := [2,71,97706809]},
    .lucas {root := 19, primeFactors := [2,3,1357039]},
    .lucas {root := 3, primeFactors := [2,3,75391]},
    .lucas {root := 3, primeFactors := [2,3,5,7,359]}])

theorem pr27756140981 : Nat.Prime 27756140981 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,907,1530107]},
    .lucas {root := 2, primeFactors := [2,59,12967]},
    .lucas {root := 3, primeFactors := [2,3,2161]},
    .lucas {root := 23, primeFactors := [2,3,5]}])

theorem pr27757744561 : Nat.Prime 27757744561 := by
  primality (cert := .witnesses [.lucas {root := 31, primeFactors := [2,3,5,7,13,41,10333]},
    .lucas {root := 5, primeFactors := [2,3,7,41]}])

theorem pr27760698041 : Nat.Prime 27760698041 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,5,694017451]},
    .lucas {root := 2, primeFactors := [2,3,5,7,271]}])

theorem pr27762236629 : Nat.Prime 27762236629 := by
  primality (cert := .witnesses [.lucas {root := 23, primeFactors := [2,3,7,4507,73331]},
    .lucas {root := 2, primeFactors := [2,3,751]},
    .lucas {root := 2, primeFactors := [2,5,7333]},
    .lucas {root := 6, primeFactors := [2,3,13,47]}])

theorem pr27762795979 : Nat.Prime 27762795979 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,23,201179681]},
    .lucas {root := 3, primeFactors := [2,5,13,311]}])

theorem pr27765314851 : Nat.Prime 27765314851 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,5,7,13,29,70141]},
    .lucas {root := 10, primeFactors := [2,3,5,7,167]}])

theorem pr27765473059 : Nat.Prime 27765473059 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,73,782611]},
    .lucas {root := 3, primeFactors := [2,3,5,19,1373]},
    .lucas {root := 2, primeFactors := [2,7]}])

theorem pr27776490121 : Nat.Prime 27776490121 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,5,5867,13151]},
    .lucas {root := 5, primeFactors := [2,7,419]},
    .lucas {root := 13, primeFactors := [2,5,263]}])

theorem pr27776611339 : Nat.Prime 27776611339 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,17,71,167,193]}])

theorem pr27784727039 : Nat.Prime 27784727039 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,13892363519]},
    .lucas {root := 11, primeFactors := [2,11,17,2185021]},
    .lucas {root := 6, primeFactors := [2,3,5,61,199]}])

theorem pr27787782899 : Nat.Prime 27787782899 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,22091,628939]},
    .lucas {root := 2, primeFactors := [2,5,47]},
    .lucas {root := 3, primeFactors := [2,3,19,613]}])

theorem pr27788220259 : Nat.Prime 27788220259 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,4631370043]},
    .lucas {root := 2, primeFactors := [2,3,13,19,67,46643]},
    .lucas {root := 2, primeFactors := [2,23321]},
    .lucas {root := 3, primeFactors := [2,5,11,53]}])

theorem pr27789135929 : Nat.Prime 27789135929 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,337,10307543]},
    .lucas {root := 5, primeFactors := [2,7,17,23,269]}])

theorem pr27789700559 : Nat.Prime 27789700559 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,43,3067,105359]},
    .lucas {root := 2, primeFactors := [2,3,7,73]},
    .lucas {root := 7, primeFactors := [2,11,4789]},
    .lucas {root := 2, primeFactors := [2,3,7,19]}])

theorem pr27793231069 : Nat.Prime 27793231069 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,3061,756649]},
    .lucas {root := 6, primeFactors := [2,3,5,17]},
    .lucas {root := 7, primeFactors := [2,3,31,113]}])

theorem pr27794399879 : Nat.Prime 27794399879 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,7,29,101,677813]},
    .lucas {root := 2, primeFactors := [2,41,4133]},
    .lucas {root := 2, primeFactors := [2,1033]},
    .lucas {root := 5, primeFactors := [2,3,43]}])

theorem pr27796264651 : Nat.Prime 27796264651 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,7,11,173,4637]},
    .lucas {root := 2, primeFactors := [2,19,61]}])

theorem pr27797889629 : Nat.Prime 27797889629 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,41,419,404533]},
    .lucas {root := 5, primeFactors := [2,3,17,661]}])

theorem pr27799259819 : Nat.Prime 27799259819 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,197,1753,3659]},
    .lucas {root := 7, primeFactors := [2,3,73]},
    .lucas {root := 2, primeFactors := [2,31,59]}])

theorem pr27799566061 : Nat.Prime 27799566061 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,7,66189443]},
    .lucas {root := 2, primeFactors := [2,11,47,64013]},
    .lucas {root := 2, primeFactors := [2,13,1231]},
    .lucas {root := 3, primeFactors := [2,3,5,41]}])

theorem pr27807028279 : Nat.Prime 27807028279 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,1889,2453417]},
    .lucas {root := 3, primeFactors := [2,59]},
    .lucas {root := 3, primeFactors := [2,7,193,227]}])

theorem pr27820600219 : Nat.Prime 27820600219 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,29,37,1440437]},
    .lucas {root := 2, primeFactors := [2,73,4933]},
    .lucas {root := 2, primeFactors := [2,3,137]}])

theorem pr27824879791 : Nat.Prime 27824879791 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,283,643,1699]},
    .lucas {root := 3, primeFactors := [2,3,283]}])

theorem pr27826317091 : Nat.Prime 27826317091 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,11,13,101,21407]},
    .lucas {root := 5, primeFactors := [2,7,11,139]}])

theorem pr27827118131 : Nat.Prime 27827118131 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,7,59,962543]},
    .lucas {root := 10, primeFactors := [2,7,197,349]}])

theorem pr27827380481 : Nat.Prime 27827380481 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,21740141]},
    .lucas {root := 2, primeFactors := [2,5,29,37483]},
    .lucas {root := 2, primeFactors := [2,3,6247]},
    .lucas {root := 5, primeFactors := [2,3,347]}])

theorem pr27827803571 : Nat.Prime 27827803571 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,7,10139,39209]},
    .lucas {root := 2, primeFactors := [2,37,137]},
    .lucas {root := 3, primeFactors := [2,13,29]}])

theorem pr27832259701 : Nat.Prime 27832259701 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,7,457,1381]},
    .lucas {root := 2, primeFactors := [2,3,5,23]}])

theorem pr27837553721 : Nat.Prime 27837553721 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,17,40937579]},
    .lucas {root := 2, primeFactors := [2,11,1860799]},
    .lucas {root := 3, primeFactors := [2,3,103,3011]},
    .lucas {root := 2, primeFactors := [2,5,7,43]}])

theorem pr27846129029 : Nat.Prime 27846129029 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,43,149,431,2521]},
    .lucas {root := 17, primeFactors := [2,3,5,7]}])

theorem pr27848675051 : Nat.Prime 27848675051 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,7,79567643]},
    .lucas {root := 2, primeFactors := [2,7,11,516673]},
    .lucas {root := 7, primeFactors := [2,3,13,23]}])

theorem pr27854436661 : Nat.Prime 27854436661 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,3,5,464240611]},
    .lucas {root := 2, primeFactors := [2,3,5,773,6673]},
    .lucas {root := 5, primeFactors := [2,3,139]}])

theorem pr27855008299 : Nat.Prime 27855008299 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,13,97,127,3221]},
    .lucas {root := 10, primeFactors := [2,5,7,23]}])

theorem pr27855292471 : Nat.Prime 27855292471 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,928509749]},
    .lucas {root := 2, primeFactors := [2,2083,111439]},
    .lucas {root := 2, primeFactors := [2,3,347]},
    .lucas {root := 15, primeFactors := [2,3,41,151]}])

theorem pr27859478761 : Nat.Prime 27859478761 := by
  primality (cert := .witnesses [.lucas {root := 29, primeFactors := [2,3,5,3529,21929]},
    .lucas {root := 17, primeFactors := [2,3,7]},
    .lucas {root := 3, primeFactors := [2,2741]},
    .lucas {root := 2, primeFactors := [2,5,137]}])

theorem pr27863194561 : Nat.Prime 27863194561 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,5,71,421,971]}])

theorem pr27869881769 : Nat.Prime 27869881769 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,457,1097,6949]},
    .lucas {root := 3, primeFactors := [2,137]},
    .lucas {root := 2, primeFactors := [2,3,193]}])

theorem pr27873256181 : Nat.Prime 27873256181 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,7,11,43,420919]},
    .lucas {root := 3, primeFactors := [2,3,31,73]}])

theorem pr27873819791 : Nat.Prime 27873819791 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,5,4517,617087]},
    .lucas {root := 2, primeFactors := [2,1129]},
    .lucas {root := 11, primeFactors := [2,3,47]},
    .lucas {root := 5, primeFactors := [2,31,37,269]}])

theorem pr27888996701 : Nat.Prime 27888996701 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,6173,45179]},
    .lucas {root := 2, primeFactors := [2,1543]},
    .lucas {root := 5, primeFactors := [2,3,257]},
    .lucas {root := 6, primeFactors := [2,7,461]}])

theorem pr27892487201 : Nat.Prime 27892487201 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,34865609]},
    .lucas {root := 3, primeFactors := [2,19,23,9973]},
    .lucas {root := 11, primeFactors := [2,3,277]}])

theorem pr27896753011 : Nat.Prime 27896753011 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,7,41,462863]},
    .lucas {root := 5, primeFactors := [2,231431]},
    .lucas {root := 7, primeFactors := [2,5,23143]},
    .lucas {root := 5, primeFactors := [2,3,7,19,29]}])

theorem pr27908532499 : Nat.Prime 27908532499 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,7,11,1259,47981]},
    .lucas {root := 2, primeFactors := [2,17,37]},
    .lucas {root := 2, primeFactors := [2,5,2399]},
    .lucas {root := 11, primeFactors := [2,11,109]}])

theorem pr27908694059 : Nat.Prime 27908694059 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,71,83,338279]},
    .lucas {root := 7, primeFactors := [2,79,2141]},
    .lucas {root := 2, primeFactors := [2,5,107]}])

theorem pr27909289379 : Nat.Prime 27909289379 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13954644689]},
    .lucas {root := 3, primeFactors := [2,79,11040067]},
    .lucas {root := 3, primeFactors := [2,3,613337]},
    .lucas {root := 3, primeFactors := [2,76667]},
    .lucas {root := 2, primeFactors := [2,38333]},
    .lucas {root := 2, primeFactors := [2,7,37]}])

theorem pr27913798961 : Nat.Prime 27913798961 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,2543,137209]},
    .lucas {root := 5, primeFactors := [2,31,41]},
    .lucas {root := 11, primeFactors := [2,3,5717]},
    .lucas {root := 2, primeFactors := [2,1429]},
    .lucas {root := 6, primeFactors := [2,3,7,17]}])

theorem pr27920838311 : Nat.Prime 27920838311 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,5,53,67,709,1109]},
    .lucas {root := 2, primeFactors := [2,277]}])

theorem pr27921723101 : Nat.Prime 27921723101 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,17,1499,10957]},
    .lucas {root := 2, primeFactors := [2,7,107]},
    .lucas {root := 5, primeFactors := [2,3,11,83]}])

theorem pr27922218281 : Nat.Prime 27922218281 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,5,11,71,893797]},
    .lucas {root := 2, primeFactors := [2,3,211,353]}])

theorem pr27925022011 : Nat.Prime 27925022011 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,930834067]},
    .lucas {root := 2, primeFactors := [2,3,701,221311]},
    .lucas {root := 3, primeFactors := [2,3,5,2459]},
    .lucas {root := 2, primeFactors := [2,1229]},
    .lucas {root := 2, primeFactors := [2,307]}])

theorem pr27925950961 : Nat.Prime 27925950961 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,43,300667]},
    .lucas {root := 2, primeFactors := [2,3,50111]},
    .lucas {root := 17, primeFactors := [2,5,5011]},
    .lucas {root := 2, primeFactors := [2,3,5,167]}])

theorem pr27930928499 : Nat.Prime 27930928499 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,17,74681627]},
    .lucas {root := 2, primeFactors := [2,43,233,3727]},
    .lucas {root := 3, primeFactors := [2,3,23]}])

theorem pr27930996389 : Nat.Prime 27930996389 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5807,1202471]},
    .lucas {root := 5, primeFactors := [2,2903]},
    .lucas {root := 5, primeFactors := [2,1451]},
    .lucas {root := 2, primeFactors := [2,5,29]},
    .lucas {root := 7, primeFactors := [2,5,120247]},
    .lucas {root := 3, primeFactors := [2,3,7,409]}])

theorem pr27931990519 : Nat.Prime 27931990519 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,6469,239879]},
    .lucas {root := 2, primeFactors := [2,3,7,11]},
    .lucas {root := 19, primeFactors := [2,31,53,73]}])

theorem pr27933881309 : Nat.Prime 27933881309 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,71,5407,18191]},
    .lucas {root := 3, primeFactors := [2,3,17,53]},
    .lucas {root := 29, primeFactors := [2,5,17,107]}])

theorem pr27936436499 : Nat.Prime 27936436499 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,17,821659897]},
    .lucas {root := 5, primeFactors := [2,3,3803981]},
    .lucas {root := 2, primeFactors := [2,5,41,4639]},
    .lucas {root := 3, primeFactors := [2,3,773]}])

theorem pr27943568339 : Nat.Prime 27943568339 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,17,29,4048619]},
    .lucas {root := 2, primeFactors := [2,7,17,17011]},
    .lucas {root := 2, primeFactors := [2,3,5,7]}])

theorem pr27944622071 : Nat.Prime 27944622071 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,5,15427,181141]},
    .lucas {root := 2, primeFactors := [2,3,857]},
    .lucas {root := 6, primeFactors := [2,3,5,3019]},
    .lucas {root := 2, primeFactors := [2,3,503]}])

theorem pr27954947771 : Nat.Prime 27954947771 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,73,5639,6791]},
    .lucas {root := 7, primeFactors := [2,2819]},
    .lucas {root := 2, primeFactors := [2,1409]},
    .lucas {root := 3, primeFactors := [2,11]},
    .lucas {root := 7, primeFactors := [2,5,7,97]}])

theorem pr27957689671 : Nat.Prime 27957689671 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,41,22729829]},
    .lucas {root := 3, primeFactors := [2,11,516587]},
    .lucas {root := 5, primeFactors := [2,7,36899]},
    .lucas {root := 2, primeFactors := [2,19,971]}])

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

theorem pr27975960959 : Nat.Prime 27975960959 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,11,2081,611069]},
    .lucas {root := 3, primeFactors := [2,5,13]},
    .lucas {root := 2, primeFactors := [2,152767]},
    .lucas {root := 3, primeFactors := [2,3,23,41]}])

theorem pr27977722411 : Nat.Prime 27977722411 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,11,84780977]},
    .lucas {root := 3, primeFactors := [2,7,108139]},
    .lucas {root := 2, primeFactors := [2,3,67,269]}])

theorem pr27978634571 : Nat.Prime 27978634571 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,137,3331,6131]},
    .lucas {root := 3, primeFactors := [2,3,5,37]},
    .lucas {root := 2, primeFactors := [2,5,613]}])

theorem pr27980315161 : Nat.Prime 27980315161 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,3,5,7,4758557]},
    .lucas {root := 2, primeFactors := [2,11,83,1303]},
    .lucas {root := 6, primeFactors := [2,3,7,31]}])

theorem pr27999514451 : Nat.Prime 27999514451 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,47,181,65827]},
    .lucas {root := 2, primeFactors := [2,3,23,53]}])

theorem pr27999764101 : Nat.Prime 27999764101 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,7,11,44893]},
    .lucas {root := 5, primeFactors := [2,3,29,43]}])

theorem pr28002289981 : Nat.Prime 28002289981 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,7,66672119]},
    .lucas {root := 13, primeFactors := [2,419,79561]},
    .lucas {root := 7, primeFactors := [2,3,5,13,17]}])

theorem pr28005214441 : Nat.Prime 28005214441 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,5,7,71,401,1171]},
    .lucas {root := 2, primeFactors := [2,3,5,13]}])

theorem pr28008768101 : Nat.Prime 28008768101 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,43,1657,3931]},
    .lucas {root := 11, primeFactors := [2,3,23]},
    .lucas {root := 2, primeFactors := [2,3,5,131]}])

theorem pr28011081299 : Nat.Prime 28011081299 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,97,1459,98963]},
    .lucas {root := 3, primeFactors := [2,3]},
    .lucas {root := 2, primeFactors := [2,49481]},
    .lucas {root := 3, primeFactors := [2,5,1237]},
    .lucas {root := 2, primeFactors := [2,3,103]}])

theorem pr28013430859 : Nat.Prime 28013430859 := by
  primality (cert := .witnesses [.lucas {root := 12, primeFactors := [2,3,7,17,173,226789]},
    .lucas {root := 2, primeFactors := [2,3,18899]},
    .lucas {root := 2, primeFactors := [2,11,859]}])

theorem pr28018430441 : Nat.Prime 28018430441 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,7,11,13,699761]},
    .lucas {root := 3, primeFactors := [2,5,8747]},
    .lucas {root := 2, primeFactors := [2,4373]},
    .lucas {root := 2, primeFactors := [2,1093]},
    .lucas {root := 5, primeFactors := [2,3,7,13]}])

theorem pr28025844191 : Nat.Prime 28025844191 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,5,17,31,5317997]},
    .lucas {root := 2, primeFactors := [2,1329499]},
    .lucas {root := 2, primeFactors := [2,3,233,317]}])

theorem pr28031318509 : Nat.Prime 28031318509 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,2693,867413]},
    .lucas {root := 2, primeFactors := [2,673]},
    .lucas {root := 2, primeFactors := [2,7,13,2383]},
    .lucas {root := 5, primeFactors := [2,3,397]}])

theorem pr28033977749 : Nat.Prime 28033977749 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,593,1688387]},
    .lucas {root := 2, primeFactors := [2,7,83,1453]},
    .lucas {root := 2, primeFactors := [2,3,11]}])

theorem pr28035220529 : Nat.Prime 28035220529 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,7,941,266009]},
    .lucas {root := 3, primeFactors := [2,41,811]}])

theorem pr28042435241 : Nat.Prime 28042435241 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,5,163,199,21613]},
    .lucas {root := 2, primeFactors := [2,3,1801]},
    .lucas {root := 11, primeFactors := [2,3,5]}])

theorem pr28053569339 : Nat.Prime 28053569339 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,23,47,564163]},
    .lucas {root := 2, primeFactors := [2,3,17,5531]},
    .lucas {root := 10, primeFactors := [2,5,7,79]}])

theorem pr28054943929 : Nat.Prime 28054943929 := by
  primality (cert := .witnesses [.lucas {root := 14, primeFactors := [2,3,11,35422909]},
    .lucas {root := 2, primeFactors := [2,3,1571,1879]},
    .lucas {root := 2, primeFactors := [2,5,157]},
    .lucas {root := 6, primeFactors := [2,3,313]}])

theorem pr28055495249 : Nat.Prime 28055495249 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,11,159406223]},
    .lucas {root := 5, primeFactors := [2,79703111]},
    .lucas {root := 11, primeFactors := [2,5,7970311]},
    .lucas {root := 3, primeFactors := [2,3,5,19,59,79]}])

theorem pr28057426871 : Nat.Prime 28057426871 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,5,11,255067517]},
    .lucas {root := 2, primeFactors := [2,11,23,2083]},
    .lucas {root := 2, primeFactors := [2,3,347]}])

theorem pr28060669699 : Nat.Prime 28060669699 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,41,631,180773]},
    .lucas {root := 2, primeFactors := [2,43,1051]},
    .lucas {root := 7, primeFactors := [2,3,5,7]}])

theorem pr28061396221 : Nat.Prime 28061396221 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,11,13,103,113,281]}])

theorem pr28066225951 : Nat.Prime 28066225951 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,7,2969971]},
    .lucas {root := 3, primeFactors := [2,3,5,98999]},
    .lucas {root := 19, primeFactors := [2,49499]},
    .lucas {root := 2, primeFactors := [2,24749]},
    .lucas {root := 2, primeFactors := [2,23,269]}])

theorem pr28070161369 : Nat.Prime 28070161369 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,1993,586849]},
    .lucas {root := 5, primeFactors := [2,3,83]},
    .lucas {root := 11, primeFactors := [2,3,6113]},
    .lucas {root := 3, primeFactors := [2,191]}])

theorem pr28071206729 : Nat.Prime 28071206729 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3508900841]},
    .lucas {root := 3, primeFactors := [2,5,457,191953]},
    .lucas {root := 10, primeFactors := [2,3,31,43]}])

theorem pr28075287379 : Nat.Prime 28075287379 := by
  primality (cert := .witnesses [.lucas {root := 26, primeFactors := [2,3,39241,119243]},
    .lucas {root := 7, primeFactors := [2,3,5,109]},
    .lucas {root := 2, primeFactors := [2,59621]},
    .lucas {root := 3, primeFactors := [2,5,11,271]}])

theorem pr28077522961 : Nat.Prime 28077522961 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,167,700537]},
    .lucas {root := 7, primeFactors := [2,3,17,101]}])

theorem pr28079506019 : Nat.Prime 28079506019 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,14039753009]},
    .lucas {root := 3, primeFactors := [2,17,37,1395047]},
    .lucas {root := 5, primeFactors := [2,697523]},
    .lucas {root := 2, primeFactors := [2,7,49823]},
    .lucas {root := 5, primeFactors := [2,29,859]}])

theorem pr28085074471 : Nat.Prime 28085074471 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,13499,23117]},
    .lucas {root := 6, primeFactors := [2,17,397]},
    .lucas {root := 2, primeFactors := [2,5779]},
    .lucas {root := 2, primeFactors := [2,3,107]}])

theorem pr28086004841 : Nat.Prime 28086004841 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,883,795187]},
    .lucas {root := 2, primeFactors := [2,3,7,6311]},
    .lucas {root := 7, primeFactors := [2,5,631]}])

theorem pr28088020819 : Nat.Prime 28088020819 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,11,13,29,376283]},
    .lucas {root := 2, primeFactors := [2,47,4003]},
    .lucas {root := 2, primeFactors := [2,3,23,29]}])

theorem pr28089514951 : Nat.Prime 28089514951 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,7,389,68771]},
    .lucas {root := 10, primeFactors := [2,5,13,23]}])

theorem pr28090674739 : Nat.Prime 28090674739 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,31,181,39733]},
    .lucas {root := 2, primeFactors := [2,3,7,11,43]}])

theorem pr28094655161 : Nat.Prime 28094655161 := by
  primality (cert := .witnesses [.lucas {root := 14, primeFactors := [2,5,11,13,4911653]},
    .lucas {root := 2, primeFactors := [2,19,64627]},
    .lucas {root := 5, primeFactors := [2,3,10771]},
    .lucas {root := 3, primeFactors := [2,3,5,359]}])

theorem pr28103632979 : Nat.Prime 28103632979 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,23,53,11527331]},
    .lucas {root := 2, primeFactors := [2,5,1152733]},
    .lucas {root := 2, primeFactors := [2,3,7,13723]},
    .lucas {root := 2, primeFactors := [2,3,2287]},
    .lucas {root := 19, primeFactors := [2,3,127]}])

theorem pr28104586529 : Nat.Prime 28104586529 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,73,223,53951]},
    .lucas {root := 7, primeFactors := [2,5,13,83]}])

theorem pr28105019231 : Nat.Prime 28105019231 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,5,1801,1560523]},
    .lucas {root := 11, primeFactors := [2,3,5]},
    .lucas {root := 2, primeFactors := [2,3,179,1453]},
    .lucas {root := 2, primeFactors := [2,3,11]}])

theorem pr28107696671 : Nat.Prime 28107696671 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,5,131,21456257]},
    .lucas {root := 3, primeFactors := [2,167627]},
    .lucas {root := 2, primeFactors := [2,83813]},
    .lucas {root := 2, primeFactors := [2,23,911]}])

theorem pr28108636121 : Nat.Prime 28108636121 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,1733,405491]},
    .lucas {root := 2, primeFactors := [2,433]},
    .lucas {root := 2, primeFactors := [2,5,23,41,43]}])

theorem pr28113610841 : Nat.Prime 28113610841 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,7,37,55381]},
    .lucas {root := 6, primeFactors := [2,3,5,13,71]}])

theorem pr28125219541 : Nat.Prime 28125219541 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,11,73,583753]},
    .lucas {root := 10, primeFactors := [2,3,13,1871]},
    .lucas {root := 14, primeFactors := [2,5,11,17]}])

theorem pr28125777839 : Nat.Prime 28125777839 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,23,26583911]},
    .lucas {root := 7, primeFactors := [2,5,2658391]},
    .lucas {root := 3, primeFactors := [2,3,5,7,12659]},
    .lucas {root := 2, primeFactors := [2,6329]},
    .lucas {root := 3, primeFactors := [2,7,113]}])

theorem pr28125909169 : Nat.Prime 28125909169 := by
  primality (cert := .witnesses [.lucas {root := 31, primeFactors := [2,3,7,23,3639481]},
    .lucas {root := 11, primeFactors := [2,3,5,13,2333]},
    .lucas {root := 2, primeFactors := [2,11,53]}])

theorem pr28139070689 : Nat.Prime 28139070689 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,23,37,1033309]},
    .lucas {root := 6, primeFactors := [2,3,28703]},
    .lucas {root := 5, primeFactors := [2,113,127]}])

theorem pr28140757069 : Nat.Prime 28140757069 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,2345063089]},
    .lucas {root := 7, primeFactors := [2,3,59,828059]},
    .lucas {root := 2, primeFactors := [2,7,11,19,283]}])

theorem pr28143926761 : Nat.Prime 28143926761 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,157,1493839]},
    .lucas {root := 3, primeFactors := [2,3,37,2243]},
    .lucas {root := 2, primeFactors := [2,19,59]}])

theorem pr28147379861 : Nat.Prime 28147379861 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,41,353,97241]},
    .lucas {root := 3, primeFactors := [2,5,11,13,17]}])

theorem pr28147921579 : Nat.Prime 28147921579 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,331,367,613]}])

theorem pr28151816939 : Nat.Prime 28151816939 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,2699,745033]},
    .lucas {root := 2, primeFactors := [2,19,71]},
    .lucas {root := 10, primeFactors := [2,3,37,839]}])

theorem pr28152210641 : Nat.Prime 28152210641 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,349,1008317]},
    .lucas {root := 2, primeFactors := [2,252079]},
    .lucas {root := 3, primeFactors := [2,3,42013]},
    .lucas {root := 6, primeFactors := [2,3,389]}])

theorem pr28152493979 : Nat.Prime 28152493979 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,1453,1383959]},
    .lucas {root := 2, primeFactors := [2,3,11]},
    .lucas {root := 11, primeFactors := [2,691979]},
    .lucas {root := 2, primeFactors := [2,7,23,307]}])

theorem pr28159556189 : Nat.Prime 28159556189 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7039889047]},
    .lucas {root := 5, primeFactors := [2,3,397,985151]},
    .lucas {root := 13, primeFactors := [2,5,17,19,61]}])

theorem pr28162820099 : Nat.Prime 28162820099 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,71,1733,16349]},
    .lucas {root := 2, primeFactors := [2,433]},
    .lucas {root := 2, primeFactors := [2,61,67]}])

theorem pr28163794951 : Nat.Prime 28163794951 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,277,225943]},
    .lucas {root := 3, primeFactors := [2,3,37657]},
    .lucas {root := 5, primeFactors := [2,3,523]}])

theorem pr28164142231 : Nat.Prime 28164142231 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,7,53,173,14627]},
    .lucas {root := 2, primeFactors := [2,71,103]}])

theorem pr28168590539 : Nat.Prime 28168590539 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,11,17,75317087]},
    .lucas {root := 5, primeFactors := [2,13,107,27073]},
    .lucas {root := 5, primeFactors := [2,3,47]}])

theorem pr28168772899 : Nat.Prime 28168772899 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,7,83,2621,3083]},
    .lucas {root := 2, primeFactors := [2,5,131]},
    .lucas {root := 2, primeFactors := [2,23,67]}])

theorem pr28172811091 : Nat.Prime 28172811091 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,23,181,225581]},
    .lucas {root := 2, primeFactors := [2,5,11279]},
    .lucas {root := 7, primeFactors := [2,5639]},
    .lucas {root := 7, primeFactors := [2,2819]},
    .lucas {root := 2, primeFactors := [2,1409]},
    .lucas {root := 3, primeFactors := [2,11]}])

theorem pr28179005779 : Nat.Prime 28179005779 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,11,1021,19913]},
    .lucas {root := 3, primeFactors := [2,19,131]}])

theorem pr28182708889 : Nat.Prime 28182708889 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,47,59,423469]},
    .lucas {root := 2, primeFactors := [2,3,1307]},
    .lucas {root := 2, primeFactors := [2,653]}])

theorem pr28183462579 : Nat.Prime 28183462579 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,181,8650541]},
    .lucas {root := 2, primeFactors := [2,5,432527]},
    .lucas {root := 5, primeFactors := [2,216263]},
    .lucas {root := 5, primeFactors := [2,108131]},
    .lucas {root := 6, primeFactors := [2,5,11,983]}])

theorem pr28186852409 : Nat.Prime 28186852409 := by
  primality (cert := .witnesses [.lucas {root := 15, primeFactors := [2,11,13,47,524231]},
    .lucas {root := 21, primeFactors := [2,5,7,7489]},
    .lucas {root := 7, primeFactors := [2,3,13]}])

theorem pr28189042621 : Nat.Prime 28189042621 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,269,1746533]},
    .lucas {root := 2, primeFactors := [2,79,5527]},
    .lucas {root := 5, primeFactors := [2,3,307]}])

theorem pr28193387531 : Nat.Prime 28193387531 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,7,11,36614789]},
    .lucas {root := 2, primeFactors := [2,7,1307671]},
    .lucas {root := 7, primeFactors := [2,3,5,7,13,479]}])

theorem pr28193446139 : Nat.Prime 28193446139 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,13,23,277,15473]},
    .lucas {root := 3, primeFactors := [2,967]}])

theorem pr28194019751 : Nat.Prime 28194019751 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,5,13,17,510299]},
    .lucas {root := 2, primeFactors := [2,255149]},
    .lucas {root := 2, primeFactors := [2,227,281]}])

theorem pr28194833941 : Nat.Prime 28194833941 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,7,13,131,39419]},
    .lucas {root := 2, primeFactors := [2,19709]},
    .lucas {root := 2, primeFactors := [2,13,379]}])

theorem pr28196406299 : Nat.Prime 28196406299 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,53,5449,48817]},
    .lucas {root := 7, primeFactors := [2,3,227]},
    .lucas {root := 5, primeFactors := [2,3,113]}])

theorem pr28201142111 : Nat.Prime 28201142111 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,5,37,76219303]},
    .lucas {root := 3, primeFactors := [2,3,97,173,757]}])

theorem pr28204764331 : Nat.Prime 28204764331 := by
  primality (cert := .witnesses [.lucas {root := 19, primeFactors := [2,3,5,9433,99667]},
    .lucas {root := 5, primeFactors := [2,3,131]},
    .lucas {root := 2, primeFactors := [2,3,7,113]}])

theorem pr28204913221 : Nat.Prime 28204913221 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,11,42734717]},
    .lucas {root := 2, primeFactors := [2,101,139,761]}])

theorem pr28209010369 : Nat.Prime 28209010369 := by
  primality (cert := .witnesses [.lucas {root := 26, primeFactors := [2,3,7,11,1908077]},
    .lucas {root := 2, primeFactors := [2,477019]},
    .lucas {root := 2, primeFactors := [2,3,26501]},
    .lucas {root := 2, primeFactors := [2,5,53]}])

theorem pr28211555219 : Nat.Prime 28211555219 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,11,183191917]},
    .lucas {root := 2, primeFactors := [2,3,2039,7487]},
    .lucas {root := 7, primeFactors := [2,1019]},
    .lucas {root := 5, primeFactors := [2,19,197]}])

theorem pr28211795849 : Nat.Prime 28211795849 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3526474481]},
    .lucas {root := 3, primeFactors := [2,5,19,139,16691]},
    .lucas {root := 6, primeFactors := [2,5,1669]},
    .lucas {root := 2, primeFactors := [2,3,139]}])

theorem pr28212376079 : Nat.Prime 28212376079 := by
  primality (cert := .witnesses [.lucas {root := 19, primeFactors := [2,17,829775767]},
    .lucas {root := 3, primeFactors := [2,3,2887,47903]},
    .lucas {root := 5, primeFactors := [2,3,13,37]},
    .lucas {root := 7, primeFactors := [2,43,557]}])

theorem pr28213604539 : Nat.Prime 28213604539 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,223,3012343]},
    .lucas {root := 5, primeFactors := [2,3,502057]},
    .lucas {root := 5, primeFactors := [2,3,19,367]}])

theorem pr28213918529 : Nat.Prime 28213918529 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,101,4364777]},
    .lucas {root := 3, primeFactors := [2,13,41969]},
    .lucas {root := 3, primeFactors := [2,43,61]}])

theorem pr28226573629 : Nat.Prime 28226573629 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,11,17,191,5987]},
    .lucas {root := 2, primeFactors := [2,41,73]}])

theorem pr28226985131 : Nat.Prime 28226985131 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,17,37,4487597]},
    .lucas {root := 2, primeFactors := [2,1121899]},
    .lucas {root := 2, primeFactors := [2,3,17,647]}])

theorem pr28228530359 : Nat.Prime 28228530359 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,7,1447,1393451]},
    .lucas {root := 3, primeFactors := [2,3,241]},
    .lucas {root := 2, primeFactors := [2,5,29,31]}])

theorem pr28232479721 : Nat.Prime 28232479721 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,705811993]},
    .lucas {root := 5, primeFactors := [2,3,29408833]},
    .lucas {root := 5, primeFactors := [2,3,31,61]}])

theorem pr28234450999 : Nat.Prime 28234450999 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,13,23,5246089]},
    .lucas {root := 19, primeFactors := [2,3,241,907]}])

theorem pr28238410181 : Nat.Prime 28238410181 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,11149,126641]},
    .lucas {root := 10, primeFactors := [2,3,929]},
    .lucas {root := 3, primeFactors := [2,5,1583]},
    .lucas {root := 5, primeFactors := [2,7,113]}])

theorem pr28242154529 : Nat.Prime 28242154529 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,281,448687]},
    .lucas {root := 5, primeFactors := [2,3,7,1187]},
    .lucas {root := 2, primeFactors := [2,593]}])

theorem pr28247611811 : Nat.Prime 28247611811 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,11,2339,109789]},
    .lucas {root := 2, primeFactors := [2,7,167]},
    .lucas {root := 10, primeFactors := [2,3,7,1307]},
    .lucas {root := 2, primeFactors := [2,653]}])

theorem pr28258330039 : Nat.Prime 28258330039 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,43,109528411]},
    .lucas {root := 11, primeFactors := [2,3,5,107,149,229]}])

theorem pr28258688131 : Nat.Prime 28258688131 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,151,6238121]},
    .lucas {root := 3, primeFactors := [2,5,7,22279]},
    .lucas {root := 3, primeFactors := [2,3,47,79]}])

theorem pr28260831199 : Nat.Prime 28260831199 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,521,9040573]},
    .lucas {root := 2, primeFactors := [2,3,71,131]}])

theorem pr28267224281 : Nat.Prime 28267224281 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,173,4084859]},
    .lucas {root := 2, primeFactors := [2,2042429]},
    .lucas {root := 2, primeFactors := [2,67,7621]},
    .lucas {root := 2, primeFactors := [2,3,5,127]}])

theorem pr28268335079 : Nat.Prime 28268335079 := by
  primality (cert := .witnesses [.lucas {root := 41, primeFactors := [2,14134167539]},
    .lucas {root := 2, primeFactors := [2,2551,2770319]},
    .lucas {root := 6, primeFactors := [2,3,5,17]},
    .lucas {root := 13, primeFactors := [2,43,32213]},
    .lucas {root := 2, primeFactors := [2,8053]},
    .lucas {root := 2, primeFactors := [2,3,11,61]}])

theorem pr28268380559 : Nat.Prime 28268380559 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,11,79,16264891]},
    .lucas {root := 3, primeFactors := [2,3,5,127,1423]},
    .lucas {root := 3, primeFactors := [2,3,79]}])

theorem pr28268431619 : Nat.Prime 28268431619 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,2019173687]},
    .lucas {root := 5, primeFactors := [2,71,14219533]},
    .lucas {root := 2, primeFactors := [2,3,394987]},
    .lucas {root := 2, primeFactors := [2,3,65831]},
    .lucas {root := 31, primeFactors := [2,5,29,227]}])

theorem pr28269769369 : Nat.Prime 28269769369 := by
  primality (cert := .witnesses [.lucas {root := 22, primeFactors := [2,3,9929,118633]},
    .lucas {root := 3, primeFactors := [2,17,73]},
    .lucas {root := 5, primeFactors := [2,3,4943]},
    .lucas {root := 7, primeFactors := [2,7,353]}])

theorem pr28271640151 : Nat.Prime 28271640151 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,13,4832759]},
    .lucas {root := 7, primeFactors := [2,7,83,4159]},
    .lucas {root := 3, primeFactors := [2,3,7,11]}])

theorem pr28272581861 : Nat.Prime 28272581861 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,6569,215197]},
    .lucas {root := 3, primeFactors := [2,821]},
    .lucas {root := 2, primeFactors := [2,3,79,227]}])

theorem pr28274441971 : Nat.Prime 28274441971 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,59,101,158161]},
    .lucas {root := 7, primeFactors := [2,3,5,659]}])

theorem pr28276956119 : Nat.Prime 28276956119 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,193,73256363]},
    .lucas {root := 5, primeFactors := [2,19,47,41017]},
    .lucas {root := 5, primeFactors := [2,3,1709]},
    .lucas {root := 3, primeFactors := [2,7,61]}])

theorem pr28280720929 : Nat.Prime 28280720929 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,73,97,41603]},
    .lucas {root := 2, primeFactors := [2,11,31,61]}])

theorem pr28282316749 : Nat.Prime 28282316749 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,336694247]},
    .lucas {root := 7, primeFactors := [2,7,557,43177]},
    .lucas {root := 5, primeFactors := [2,3,7,257]}])

theorem pr28284060419 : Nat.Prime 28284060419 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,6551,2158759]},
    .lucas {root := 17, primeFactors := [2,5,131]},
    .lucas {root := 3, primeFactors := [2,3,7,5711]},
    .lucas {root := 19, primeFactors := [2,5,571]}])

theorem pr28284390821 : Nat.Prime 28284390821 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,7,202031363]},
    .lucas {root := 2, primeFactors := [2,13,227,34231]},
    .lucas {root := 6, primeFactors := [2,3,5,7,163]}])

theorem pr28284790319 : Nat.Prime 28284790319 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,14142395159]},
    .lucas {root := 7, primeFactors := [2,23,14011,21943]},
    .lucas {root := 2, primeFactors := [2,3,5,467]},
    .lucas {root := 5, primeFactors := [2,3,23,53]}])

theorem pr28287071209 : Nat.Prime 28287071209 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,11,31,34913]},
    .lucas {root := 3, primeFactors := [2,1091]},
    .lucas {root := 2, primeFactors := [2,5,109]}])

theorem pr28288771811 : Nat.Prime 28288771811 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,13,29,103,263,277]}])

theorem pr28289966321 : Nat.Prime 28289966321 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,5,7,11,29,158363]},
    .lucas {root := 2, primeFactors := [2,79181]},
    .lucas {root := 2, primeFactors := [2,5,37,107]}])

theorem pr28297734029 : Nat.Prime 28297734029 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,29,107,2279869]},
    .lucas {root := 2, primeFactors := [2,3,189989]},
    .lucas {root := 2, primeFactors := [2,47497]},
    .lucas {root := 5, primeFactors := [2,3,1979]},
    .lucas {root := 2, primeFactors := [2,23,43]}])

theorem pr28299168179 : Nat.Prime 28299168179 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,26083,542483]},
    .lucas {root := 7, primeFactors := [2,3,7,23]},
    .lucas {root := 2, primeFactors := [2,271241]},
    .lucas {root := 3, primeFactors := [2,5,6781]},
    .lucas {root := 2, primeFactors := [2,3,5,113]}])

theorem pr28299933271 : Nat.Prime 28299933271 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,7,311,144439]},
    .lucas {root := 6, primeFactors := [2,3,7,19,181]}])

theorem pr28300805419 : Nat.Prime 28300805419 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,29,73,283,7873]},
    .lucas {root := 5, primeFactors := [2,3,41]}])

theorem pr28304166109 : Nat.Prime 28304166109 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,41851,56359]},
    .lucas {root := 15, primeFactors := [2,3,5,31]},
    .lucas {root := 3, primeFactors := [2,3,31,101]}])

theorem pr28307176679 : Nat.Prime 28307176679 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,11,1286689849]},
    .lucas {root := 17, primeFactors := [2,3,4651,11527]},
    .lucas {root := 3, primeFactors := [2,3,5,31]},
    .lucas {root := 5, primeFactors := [2,3,17,113]}])

theorem pr28307217559 : Nat.Prime 28307217559 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,37,127509989]},
    .lucas {root := 2, primeFactors := [2,19,991,1693]},
    .lucas {root := 2, primeFactors := [2,3,47]}])

theorem pr28308505219 : Nat.Prime 28308505219 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,674012029]},
    .lucas {root := 2, primeFactors := [2,3,401,140069]},
    .lucas {root := 2, primeFactors := [2,19,97]}])

theorem pr28309526911 : Nat.Prime 28309526911 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,7,59,761623]},
    .lucas {root := 3, primeFactors := [2,3,23,5519]},
    .lucas {root := 13, primeFactors := [2,31,89]}])

theorem pr28316788309 : Nat.Prime 28316788309 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,27271,28843]},
    .lucas {root := 6, primeFactors := [2,3,5,101]},
    .lucas {root := 2, primeFactors := [2,3,11,19,23]}])

theorem pr28318176769 : Nat.Prime 28318176769 := by
  primality (cert := .witnesses [.lucas {root := 23, primeFactors := [2,3,7,17,154927]},
    .lucas {root := 3, primeFactors := [2,3,19,151]}])

theorem pr28318879751 : Nat.Prime 28318879751 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,5,7,31,151,3457]},
    .lucas {root := 7, primeFactors := [2,3]}])

theorem pr28322692439 : Nat.Prime 28322692439 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,37,43,8900909]},
    .lucas {root := 2, primeFactors := [2,23,96749]},
    .lucas {root := 2, primeFactors := [2,19,67]}])

theorem pr28325856211 : Nat.Prime 28325856211 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,131,7207597]},
    .lucas {root := 2, primeFactors := [2,3,11,6067]},
    .lucas {root := 2, primeFactors := [2,3,337]}])

theorem pr28338912419 : Nat.Prime 28338912419 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,659,21501451]},
    .lucas {root := 21, primeFactors := [2,3,5,5309]},
    .lucas {root := 2, primeFactors := [2,1327]},
    .lucas {root := 3, primeFactors := [2,3,13,17]}])

theorem pr28345032899 : Nat.Prime 28345032899 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,13,97,1605587]},
    .lucas {root := 2, primeFactors := [2,802793]},
    .lucas {root := 3, primeFactors := [2,23,4363]},
    .lucas {root := 2, primeFactors := [2,3,727]}])

theorem pr28345515421 : Nat.Prime 28345515421 := by
  primality (cert := .witnesses [.lucas {root := 18, primeFactors := [2,3,5,17,653,42557]},
    .lucas {root := 2, primeFactors := [2,10639]},
    .lucas {root := 6, primeFactors := [2,3,197]}])

theorem pr28350150271 : Nat.Prime 28350150271 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,13,439,165587]},
    .lucas {root := 2, primeFactors := [2,82793]},
    .lucas {root := 3, primeFactors := [2,79,131]}])

theorem pr28365829631 : Nat.Prime 28365829631 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,5,47,3019,19991]},
    .lucas {root := 2, primeFactors := [2,3,503]},
    .lucas {root := 11, primeFactors := [2,5,1999]},
    .lucas {root := 3, primeFactors := [2,3,37]}])

theorem pr28367845301 : Nat.Prime 28367845301 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,283678453]},
    .lucas {root := 2, primeFactors := [2,3,739,10663]},
    .lucas {root := 3, primeFactors := [2,3,1777]},
    .lucas {root := 5, primeFactors := [2,3,37]}])

theorem pr28368112901 : Nat.Prime 28368112901 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,283681129]},
    .lucas {root := 33, primeFactors := [2,3,11820047]},
    .lucas {root := 7, primeFactors := [2,7,844289]},
    .lucas {root := 3, primeFactors := [2,17,97]}])

theorem pr28376847371 : Nat.Prime 28376847371 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,47,367,164513]},
    .lucas {root := 3, primeFactors := [2,53,97]}])

theorem pr28387581091 : Nat.Prime 28387581091 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,11,86022973]},
    .lucas {root := 5, primeFactors := [2,3,7,47,269]}])

theorem pr28389027679 : Nat.Prime 28389027679 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,11,43,10003181]},
    .lucas {root := 2, primeFactors := [2,5,11,41,1109]},
    .lucas {root := 2, primeFactors := [2,277]}])

theorem pr28392173921 : Nat.Prime 28392173921 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,11,29,556273]},
    .lucas {root := 10, primeFactors := [2,3,3863]},
    .lucas {root := 5, primeFactors := [2,1931]},
    .lucas {root := 2, primeFactors := [2,5,193]}])

theorem pr28395690329 : Nat.Prime 28395690329 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,47,449,168197]},
    .lucas {root := 2, primeFactors := [2,7,6007]},
    .lucas {root := 3, primeFactors := [2,3,7,11,13]}])

theorem pr28396259401 : Nat.Prime 28396259401 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,17,2783947]},
    .lucas {root := 2, primeFactors := [2,3,11,42181]},
    .lucas {root := 10, primeFactors := [2,3,5,19,37]}])

theorem pr28400253769 : Nat.Prime 28400253769 := by
  primality (cert := .witnesses [.lucas {root := 21, primeFactors := [2,3,257,541,2837]},
    .lucas {root := 2, primeFactors := [2,709]}])

theorem pr28401219901 : Nat.Prime 28401219901 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,31556911]},
    .lucas {root := 6, primeFactors := [2,3,5,7,11,19,719]}])

theorem pr28402448929 : Nat.Prime 28402448929 := by
  primality (cert := .witnesses [.lucas {root := 22, primeFactors := [2,3,7,47,269,3343]},
    .lucas {root := 5, primeFactors := [2,3,557]}])

theorem pr28403396911 : Nat.Prime 28403396911 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,7,31,1454347]},
    .lucas {root := 2, primeFactors := [2,3,43,1879]},
    .lucas {root := 6, primeFactors := [2,3,313]}])

theorem pr28404697879 : Nat.Prime 28404697879 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,47,229,146617]},
    .lucas {root := 10, primeFactors := [2,3,41,149]}])

theorem pr28405950211 : Nat.Prime 28405950211 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,11,79,121067]},
    .lucas {root := 2, primeFactors := [2,11,5503]},
    .lucas {root := 3, primeFactors := [2,3,7,131]}])

theorem pr28411067389 : Nat.Prime 28411067389 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,11,1493,144163]},
    .lucas {root := 2, primeFactors := [2,373]},
    .lucas {root := 3, primeFactors := [2,3,8009]},
    .lucas {root := 3, primeFactors := [2,7,11,13]}])

theorem pr28415455181 : Nat.Prime 28415455181 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,7,202967537]},
    .lucas {root := 3, primeFactors := [2,83,152837]},
    .lucas {root := 2, primeFactors := [2,19,2011]},
    .lucas {root := 3, primeFactors := [2,3,5,67]}])

theorem pr28415472871 : Nat.Prime 28415472871 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,79,983,12197]},
    .lucas {root := 2, primeFactors := [2,3049]},
    .lucas {root := 11, primeFactors := [2,3,127]}])

theorem pr28415537641 : Nat.Prime 28415537641 := by
  primality (cert := .witnesses [.lucas {root := 31, primeFactors := [2,3,5,7,71,167,317]}])

theorem pr28418178311 : Nat.Prime 28418178311 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,5,23,181,682637]},
    .lucas {root := 2, primeFactors := [2,157,1087]},
    .lucas {root := 3, primeFactors := [2,3,181]}])

theorem pr28418726309 : Nat.Prime 28418726309 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,23,37,617,1933]},
    .lucas {root := 5, primeFactors := [2,3,7,23]}])

theorem pr28426988729 : Nat.Prime 28426988729 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,2729,1302079]},
    .lucas {root := 3, primeFactors := [2,11,31]},
    .lucas {root := 3, primeFactors := [2,3,41,67,79]}])

theorem pr28429569601 : Nat.Prime 28429569601 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,5922827]},
    .lucas {root := 2, primeFactors := [2,7,13,4649]},
    .lucas {root := 3, primeFactors := [2,7,83]}])

theorem pr28430230319 : Nat.Prime 28430230319 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,7,2029,142979]},
    .lucas {root := 2, primeFactors := [2,3,13]},
    .lucas {root := 2, primeFactors := [2,11,67,97]}])

theorem pr28431008789 : Nat.Prime 28431008789 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,13,1051,74317]},
    .lucas {root := 7, primeFactors := [2,3,5,7]},
    .lucas {root := 2, primeFactors := [2,3,11,563]}])

theorem pr28433380961 : Nat.Prime 28433380961 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,163,211,5167]},
    .lucas {root := 6, primeFactors := [2,3,7,41]}])

theorem pr28437270661 : Nat.Prime 28437270661 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,29,5447753]},
    .lucas {root := 3, primeFactors := [2,17,41,977]}])

theorem pr28438140961 : Nat.Prime 28438140961 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,2194301]},
    .lucas {root := 2, primeFactors := [2,5,21943]},
    .lucas {root := 5, primeFactors := [2,3,23,53]}])

theorem pr28451550079 : Nat.Prime 28451550079 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,31,2428021]},
    .lucas {root := 10, primeFactors := [2,3,5,7,41,47]}])

theorem pr28460298109 : Nat.Prime 28460298109 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,11,523,412253]},
    .lucas {root := 2, primeFactors := [2,23,4481]},
    .lucas {root := 3, primeFactors := [2,5,7]}])

theorem pr28463391259 : Nat.Prime 28463391259 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,4743898543]},
    .lucas {root := 3, primeFactors := [2,3,601,146173]},
    .lucas {root := 5, primeFactors := [2,3,13,937]}])

theorem pr28464262049 : Nat.Prime 28464262049 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,889508189]},
    .lucas {root := 2, primeFactors := [2,222377047]},
    .lucas {root := 3, primeFactors := [2,3,29,1278029]},
    .lucas {root := 2, primeFactors := [2,283,1129]},
    .lucas {root := 11, primeFactors := [2,3,47]}])

theorem pr28471249099 : Nat.Prime 28471249099 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,2953,535637]},
    .lucas {root := 13, primeFactors := [2,3,41]},
    .lucas {root := 2, primeFactors := [2,17,7877]},
    .lucas {root := 2, primeFactors := [2,11,179]}])

theorem pr28473263209 : Nat.Prime 28473263209 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,13,3380017]},
    .lucas {root := 10, primeFactors := [2,3,67,1051]},
    .lucas {root := 7, primeFactors := [2,3,5,7]}])

theorem pr28477847669 : Nat.Prime 28477847669 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,2297,3099461]},
    .lucas {root := 5, primeFactors := [2,7,41]},
    .lucas {root := 2, primeFactors := [2,5,7,13,131]}])

theorem pr28479984479 : Nat.Prime 28479984479 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,11,1294544749]},
    .lucas {root := 6, primeFactors := [2,3,7,31,497137]},
    .lucas {root := 5, primeFactors := [2,3,10357]},
    .lucas {root := 2, primeFactors := [2,3,863]}])

theorem pr28482035069 : Nat.Prime 28482035069 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,21149,336683]},
    .lucas {root := 3, primeFactors := [2,17,311]},
    .lucas {root := 2, primeFactors := [2,71,2371]},
    .lucas {root := 2, primeFactors := [2,3,5,79]}])

theorem pr28484144561 : Nat.Prime 28484144561 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,356051807]},
    .lucas {root := 5, primeFactors := [2,11,73,3037]},
    .lucas {root := 2, primeFactors := [2,3,11,23]}])

theorem pr28490285479 : Nat.Prime 28490285479 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,8017,592289]},
    .lucas {root := 5, primeFactors := [2,3,167]},
    .lucas {root := 3, primeFactors := [2,83,223]}])

theorem pr28490643131 : Nat.Prime 28490643131 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,29,149,659353]},
    .lucas {root := 5, primeFactors := [2,3,83,331]}])

theorem pr28492075949 : Nat.Prime 28492075949 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,7253,140297]},
    .lucas {root := 2, primeFactors := [2,7,37]},
    .lucas {root := 3, primeFactors := [2,13,19,71]}])

theorem pr28509370009 : Nat.Prime 28509370009 := by
  primality (cert := .witnesses [.lucas {root := 23, primeFactors := [2,3,7,41,157,643]}])

theorem pr28515074719 : Nat.Prime 28515074719 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,13,365577881]},
    .lucas {root := 6, primeFactors := [2,5,61,149827]},
    .lucas {root := 3, primeFactors := [2,3,24971]},
    .lucas {root := 2, primeFactors := [2,5,11,227]}])

theorem pr28517821219 : Nat.Prime 28517821219 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,59,26852939]},
    .lucas {root := 2, primeFactors := [2,7,1918067]},
    .lucas {root := 2, primeFactors := [2,103,9311]},
    .lucas {root := 7, primeFactors := [2,5,7,19]}])

theorem pr28523703959 : Nat.Prime 28523703959 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,487,29285117]},
    .lucas {root := 2, primeFactors := [2,7,179,5843]},
    .lucas {root := 2, primeFactors := [2,23,127]}])

theorem pr28526211799 : Nat.Prime 28526211799 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,7,523,1298653]},
    .lucas {root := 5, primeFactors := [2,3,31,3491]},
    .lucas {root := 2, primeFactors := [2,5,349]}])

theorem pr28529180189 : Nat.Prime 28529180189 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,37,173,593,1879]},
    .lucas {root := 6, primeFactors := [2,3,313]}])

theorem pr28536482521 : Nat.Prime 28536482521 := by
  primality (cert := .witnesses [.lucas {root := 37, primeFactors := [2,3,5,7,13,290359]},
    .lucas {root := 6, primeFactors := [2,3,19,283]}])

theorem pr28538211179 : Nat.Prime 28538211179 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,107,9739,13693]},
    .lucas {root := 3, primeFactors := [2,3,541]},
    .lucas {root := 6, primeFactors := [2,3,7,163]}])

theorem pr28543520171 : Nat.Prime 28543520171 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,11,259486547]},
    .lucas {root := 2, primeFactors := [2,11,163,269]}])

theorem pr28549757549 : Nat.Prime 28549757549 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,13,107,5131157]},
    .lucas {root := 2, primeFactors := [2,1103,1163]},
    .lucas {root := 5, primeFactors := [2,19,29]},
    .lucas {root := 5, primeFactors := [2,7,83]}])

theorem pr28552604359 : Nat.Prime 28552604359 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,67,71026379]},
    .lucas {root := 2, primeFactors := [2,769,46181]},
    .lucas {root := 2, primeFactors := [2,5,2309]},
    .lucas {root := 2, primeFactors := [2,577]}])

theorem pr28553886391 : Nat.Prime 28553886391 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,4513,210901]},
    .lucas {root := 7, primeFactors := [2,3,47]},
    .lucas {root := 2, primeFactors := [2,3,5,19,37]}])

theorem pr28555725701 : Nat.Prime 28555725701 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,701,407357]},
    .lucas {root := 2, primeFactors := [2,101839]},
    .lucas {root := 15, primeFactors := [2,3,11,1543]},
    .lucas {root := 5, primeFactors := [2,3,257]}])

theorem pr28561190951 : Nat.Prime 28561190951 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,5,1427,400297]},
    .lucas {root := 2, primeFactors := [2,23,31]},
    .lucas {root := 5, primeFactors := [2,3,13,1283]},
    .lucas {root := 2, primeFactors := [2,641]}])

theorem pr28562140111 : Nat.Prime 28562140111 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,7,83,1638677]},
    .lucas {root := 2, primeFactors := [2,13,31513]},
    .lucas {root := 7, primeFactors := [2,3,13,101]}])

theorem pr28570874281 : Nat.Prime 28570874281 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,13,71,257953]},
    .lucas {root := 5, primeFactors := [2,3,2687]},
    .lucas {root := 5, primeFactors := [2,17,79]}])

theorem pr28580148109 : Nat.Prime 28580148109 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,264631001]},
    .lucas {root := 3, primeFactors := [2,5,264631]},
    .lucas {root := 15, primeFactors := [2,3,5,8821]},
    .lucas {root := 2, primeFactors := [2,3,5,7]}])

theorem pr28580499529 : Nat.Prime 28580499529 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,7,2851,59671]},
    .lucas {root := 2, primeFactors := [2,3,5,19]},
    .lucas {root := 12, primeFactors := [2,3,5,13,17]}])

theorem pr28582991141 : Nat.Prime 28582991141 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,11,17,71,107641]},
    .lucas {root := 11, primeFactors := [2,3,5,13,23]}])

theorem pr28588398889 : Nat.Prime 28588398889 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,7,2371,10253]},
    .lucas {root := 2, primeFactors := [2,3,5,79]},
    .lucas {root := 2, primeFactors := [2,11,233]}])

theorem pr28591773481 : Nat.Prime 28591773481 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,79421593]},
    .lucas {root := 7, primeFactors := [2,3,41,80713]},
    .lucas {root := 5, primeFactors := [2,3,19,59]}])

theorem pr28594692611 : Nat.Prime 28594692611 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,5,11,37,7025723]},
    .lucas {root := 2, primeFactors := [2,11,319351]},
    .lucas {root := 6, primeFactors := [2,3,5,2129]},
    .lucas {root := 3, primeFactors := [2,7,19]}])

theorem pr28595464939 : Nat.Prime 28595464939 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,317,1670491]},
    .lucas {root := 2, primeFactors := [2,3,5,23,269]}])

theorem pr28595592821 : Nat.Prime 28595592821 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,37,2749,14057]},
    .lucas {root := 6, primeFactors := [2,3,229]},
    .lucas {root := 3, primeFactors := [2,7,251]}])

theorem pr28595845381 : Nat.Prime 28595845381 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,5,43,11083661]},
    .lucas {root := 2, primeFactors := [2,5,7,17,4657]},
    .lucas {root := 15, primeFactors := [2,3,97]}])

theorem pr28602513409 : Nat.Prime 28602513409 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,7,665051]},
    .lucas {root := 6, primeFactors := [2,5,47,283]}])

theorem pr28605790691 : Nat.Prime 28605790691 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,17,23,59,124001]},
    .lucas {root := 3, primeFactors := [2,5,31]}])

theorem pr28609988161 : Nat.Prime 28609988161 := by
  primality (cert := .witnesses [.lucas {root := 23, primeFactors := [2,3,5,13,17,134851]},
    .lucas {root := 2, primeFactors := [2,3,5,29,31]}])

theorem pr28610877569 : Nat.Prime 28610877569 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,13,613,4007]},
    .lucas {root := 5, primeFactors := [2,2003]},
    .lucas {root := 5, primeFactors := [2,7,11,13]}])

theorem pr28611561019 : Nat.Prime 28611561019 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,277,1049,16411]},
    .lucas {root := 3, primeFactors := [2,131]},
    .lucas {root := 3, primeFactors := [2,3,5,547]}])

theorem pr28616950781 : Nat.Prime 28616950781 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,11,1049,124001]},
    .lucas {root := 3, primeFactors := [2,131]},
    .lucas {root := 3, primeFactors := [2,5,31]}])

theorem pr28618851949 : Nat.Prime 28618851949 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,67,35595587]},
    .lucas {root := 2, primeFactors := [2,13,17,29,2777]},
    .lucas {root := 3, primeFactors := [2,347]}])

theorem pr28624894801 : Nat.Prime 28624894801 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,101,103,2293]},
    .lucas {root := 2, primeFactors := [2,3,191]}])

theorem pr28626861829 : Nat.Prime 28626861829 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,2385571819]},
    .lucas {root := 2, primeFactors := [2,3,7,17,37,73,1237]},
    .lucas {root := 2, primeFactors := [2,3,103]}])

theorem pr28627956169 : Nat.Prime 28627956169 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,7,79,461,4679]},
    .lucas {root := 11, primeFactors := [2,2339]},
    .lucas {root := 2, primeFactors := [2,7,167]}])

theorem pr28636377709 : Nat.Prime 28636377709 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,2386364809]},
    .lucas {root := 7, primeFactors := [2,3,43,2312369]},
    .lucas {root := 3, primeFactors := [2,43,3361]},
    .lucas {root := 22, primeFactors := [2,3,5,7]}])

theorem pr28638712849 : Nat.Prime 28638712849 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,3373,176887]},
    .lucas {root := 5, primeFactors := [2,3,281]},
    .lucas {root := 3, primeFactors := [2,3,31,317]}])

theorem pr28639606031 : Nat.Prime 28639606031 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,5,7,211,1939039]},
    .lucas {root := 6, primeFactors := [2,3,23,14051]},
    .lucas {root := 2, primeFactors := [2,5,281]}])

theorem pr28648516451 : Nat.Prime 28648516451 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,17,1291,26107]},
    .lucas {root := 2, primeFactors := [2,3,5,43]},
    .lucas {root := 2, primeFactors := [2,3,19,229]}])

theorem pr28649503811 : Nat.Prime 28649503811 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,17,168526493]},
    .lucas {root := 2, primeFactors := [2,42131623]},
    .lucas {root := 7, primeFactors := [2,3,13,540149]},
    .lucas {root := 2, primeFactors := [2,7,101,191]}])

theorem pr28649909009 : Nat.Prime 28649909009 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,199,1285441]},
    .lucas {root := 7, primeFactors := [2,3,5,13,103]}])

theorem pr28652795519 : Nat.Prime 28652795519 := by
  primality (cert := .witnesses [.lucas {root := 43, primeFactors := [2,59,1753,138517]},
    .lucas {root := 7, primeFactors := [2,3,73]},
    .lucas {root := 6, primeFactors := [2,3,7,17,97]}])

theorem pr28652941549 : Nat.Prime 28652941549 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,11,67,154277]},
    .lucas {root := 2, primeFactors := [2,38569]},
    .lucas {root := 14, primeFactors := [2,3,1607]},
    .lucas {root := 5, primeFactors := [2,11,73]}])

theorem pr28653529459 : Nat.Prime 28653529459 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,20231,236053]},
    .lucas {root := 29, primeFactors := [2,5,7,17]},
    .lucas {root := 2, primeFactors := [2,3,79,83]}])

theorem pr28655609561 : Nat.Prime 28655609561 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,367,1327,1471]},
    .lucas {root := 3, primeFactors := [2,3,13,17]},
    .lucas {root := 6, primeFactors := [2,3,5,7]}])

theorem pr28656783391 : Nat.Prime 28656783391 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,1531,623923]},
    .lucas {root := 2, primeFactors := [2,3,5,17]},
    .lucas {root := 2, primeFactors := [2,3,13,19,421]}])

theorem pr28657004549 : Nat.Prime 28657004549 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,353,20295329]},
    .lucas {root := 3, primeFactors := [2,31,41,499]}])

theorem pr28662783991 : Nat.Prime 28662783991 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,281,3400093]},
    .lucas {root := 6, primeFactors := [2,3,94447]},
    .lucas {root := 5, primeFactors := [2,3,11,53]}])

theorem pr28663859491 : Nat.Prime 28663859491 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,7,8597,15877]},
    .lucas {root := 2, primeFactors := [2,7,307]},
    .lucas {root := 5, primeFactors := [2,3,7]}])

theorem pr28664291231 : Nat.Prime 28664291231 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,5,2866429123]},
    .lucas {root := 2, primeFactors := [2,3,477738187]},
    .lucas {root := 3, primeFactors := [2,3,127,626953]},
    .lucas {root := 5, primeFactors := [2,3,151,173]}])

theorem pr28665503189 : Nat.Prime 28665503189 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,1987,515233]},
    .lucas {root := 2, primeFactors := [2,3,331]},
    .lucas {root := 15, primeFactors := [2,3,1789]},
    .lucas {root := 6, primeFactors := [2,3,149]}])

theorem pr28667254729 : Nat.Prime 28667254729 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,3,7,170638421]},
    .lucas {root := 3, primeFactors := [2,5,79,107999]},
    .lucas {root := 13, primeFactors := [2,11,4909]},
    .lucas {root := 6, primeFactors := [2,3,409]}])

theorem pr28668652921 : Nat.Prime 28668652921 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,26545049]},
    .lucas {root := 3, primeFactors := [2,1129,2939]},
    .lucas {root := 11, primeFactors := [2,3,47]},
    .lucas {root := 2, primeFactors := [2,13,113]}])

theorem pr28676561209 : Nat.Prime 28676561209 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,1194856717]},
    .lucas {root := 2, primeFactors := [2,3,23,4329191]},
    .lucas {root := 17, primeFactors := [2,5,41,10559]},
    .lucas {root := 23, primeFactors := [2,5279]},
    .lucas {root := 7, primeFactors := [2,7,13,29]}])

theorem pr28683040931 : Nat.Prime 28683040931 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,2868304093]},
    .lucas {root := 5, primeFactors := [2,3,239025341]},
    .lucas {root := 2, primeFactors := [2,5,859,13913]},
    .lucas {root := 3, primeFactors := [2,37,47]}])

theorem pr28683567599 : Nat.Prime 28683567599 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,7,2048826257]},
    .lucas {root := 3, primeFactors := [2,47,2724503]},
    .lucas {root := 10, primeFactors := [2,11,59,2099]},
    .lucas {root := 2, primeFactors := [2,1049]},
    .lucas {root := 3, primeFactors := [2,131]}])

theorem pr28685289229 : Nat.Prime 28685289229 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,22391,106759]},
    .lucas {root := 13, primeFactors := [2,5,2239]},
    .lucas {root := 3, primeFactors := [2,3,373]},
    .lucas {root := 6, primeFactors := [2,3,659]}])

theorem pr28685978921 : Nat.Prime 28685978921 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,673,1065601]},
    .lucas {root := 14, primeFactors := [2,3,5,37]}])

theorem pr28686372199 : Nat.Prime 28686372199 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,11,434642003]},
    .lucas {root := 2, primeFactors := [2,89,2441809]},
    .lucas {root := 11, primeFactors := [2,3,31,547]}])

theorem pr28692598621 : Nat.Prime 28692598621 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,7,1289,52999]},
    .lucas {root := 6, primeFactors := [2,7,23]},
    .lucas {root := 3, primeFactors := [2,3,11,73]}])

theorem pr28692606031 : Nat.Prime 28692606031 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,11,23,547,6911]},
    .lucas {root := 7, primeFactors := [2,5,691]}])

theorem pr28695411221 : Nat.Prime 28695411221 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,7,204967223]},
    .lucas {root := 5, primeFactors := [2,431,237781]},
    .lucas {root := 2, primeFactors := [2,3,5,1321]},
    .lucas {root := 13, primeFactors := [2,3,5,11]}])

theorem pr28700687429 : Nat.Prime 28700687429 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,47,233,93601]},
    .lucas {root := 22, primeFactors := [2,3,5,13]}])

theorem pr28701264629 : Nat.Prime 28701264629 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,17,67,6299663]},
    .lucas {root := 5, primeFactors := [2,3149831]},
    .lucas {root := 11, primeFactors := [2,5,314983]},
    .lucas {root := 5, primeFactors := [2,3,19,307]}])

theorem pr28702069549 : Nat.Prime 28702069549 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,2391839129]},
    .lucas {root := 6, primeFactors := [2,7,223,191531]},
    .lucas {root := 2, primeFactors := [2,5,107,179]}])

theorem pr28706398649 : Nat.Prime 28706398649 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3588299831]},
    .lucas {root := 7, primeFactors := [2,5,557,701,919]}])

theorem pr28709113921 : Nat.Prime 28709113921 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,853,35059]},
    .lucas {root := 10, primeFactors := [2,3,5843]},
    .lucas {root := 2, primeFactors := [2,23,127]}])

theorem pr28709590051 : Nat.Prime 28709590051 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,821,25903]},
    .lucas {root := 5, primeFactors := [2,3,1439]},
    .lucas {root := 7, primeFactors := [2,719]}])

theorem pr28709749951 : Nat.Prime 28709749951 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,7,101,270719]},
    .lucas {root := 7, primeFactors := [2,7,61,317]}])

theorem pr28713767549 : Nat.Prime 28713767549 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,23,43,79,1163]},
    .lucas {root := 5, primeFactors := [2,7,83]}])

theorem pr28714624199 : Nat.Prime 28714624199 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,13,431,2562433]},
    .lucas {root := 5, primeFactors := [2,3,6673]},
    .lucas {root := 5, primeFactors := [2,3,139]}])

theorem pr28714816859 : Nat.Prime 28714816859 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,7,13,17,1861,4987]},
    .lucas {root := 2, primeFactors := [2,3,5,31]},
    .lucas {root := 2, primeFactors := [2,3,277]}])

theorem pr28716304909 : Nat.Prime 28716304909 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,23,3037,34259]},
    .lucas {root := 2, primeFactors := [2,3,11,23]},
    .lucas {root := 2, primeFactors := [2,7,2447]},
    .lucas {root := 5, primeFactors := [2,1223]},
    .lucas {root := 5, primeFactors := [2,13,47]}])

theorem pr28722239981 : Nat.Prime 28722239981 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,7,139,683,2161]},
    .lucas {root := 23, primeFactors := [2,3,5]}])

theorem pr28724303029 : Nat.Prime 28724303029 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,17,8282671]},
    .lucas {root := 6, primeFactors := [2,3,5,11,19,1321]},
    .lucas {root := 13, primeFactors := [2,3,5,11]}])

theorem pr28724524781 : Nat.Prime 28724524781 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,7,269,457,1669]},
    .lucas {root := 2, primeFactors := [2,3,139]}])

theorem pr28725776701 : Nat.Prime 28725776701 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,5,41,503,4643]},
    .lucas {root := 5, primeFactors := [2,11,211]}])

theorem pr28738832561 : Nat.Prime 28738832561 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,5,359235407]},
    .lucas {root := 5, primeFactors := [2,181,992363]},
    .lucas {root := 2, primeFactors := [2,7,73,971]}])

theorem pr28739619091 : Nat.Prime 28739619091 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,7,13,619,5669]},
    .lucas {root := 3, primeFactors := [2,13,109]}])

theorem pr28740355001 : Nat.Prime 28740355001 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,7,821153]},
    .lucas {root := 3, primeFactors := [2,67,383]}])

theorem pr28747418321 : Nat.Prime 28747418321 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,14879,24151]},
    .lucas {root := 7, primeFactors := [2,43,173]},
    .lucas {root := 6, primeFactors := [2,3,5,7,23]}])

theorem pr28748021329 : Nat.Prime 28748021329 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,13,523,29363]},
    .lucas {root := 2, primeFactors := [2,53,277]}])

theorem pr28749821239 : Nat.Prime 28749821239 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,12391,42967]},
    .lucas {root := 26, primeFactors := [2,3,5,7,59]},
    .lucas {root := 3, primeFactors := [2,3,7,11,31]}])

end DC1429
