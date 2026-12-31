import Mathlib
namespace DC1429

theorem pr226789 : Nat.Prime 226789 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,18899]},
    .lucas {root := 2, primeFactors := [2,11,859]}])

theorem pr227053 : Nat.Prime 227053 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,17,53]}])

theorem pr227407 : Nat.Prime 227407 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,151,251]}])

theorem pr227533 : Nat.Prime 227533 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,67,283]}])

theorem pr227651 : Nat.Prime 227651 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,29,157]}])

theorem pr227729 : Nat.Prime 227729 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,43,331]}])

theorem pr228131 : Nat.Prime 228131 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,7,3259]},
    .lucas {root := 3, primeFactors := [2,3,181]}])

theorem pr229841 : Nat.Prime 229841 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,13,17]}])

theorem pr229897 : Nat.Prime 229897 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,31,103]}])

theorem pr230089 : Nat.Prime 230089 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,9587]},
    .lucas {root := 2, primeFactors := [2,4793]},
    .lucas {root := 3, primeFactors := [2,599]}])

theorem pr230873 : Nat.Prime 230873 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,28859]},
    .lucas {root := 2, primeFactors := [2,47,307]}])

theorem pr230891 : Nat.Prime 230891 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,5,11,2099]},
    .lucas {root := 2, primeFactors := [2,1049]},
    .lucas {root := 3, primeFactors := [2,131]}])

theorem pr232049 : Nat.Prime 232049 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,14503]},
    .lucas {root := 3, primeFactors := [2,3,2417]},
    .lucas {root := 3, primeFactors := [2,151]}])

theorem pr232961 : Nat.Prime 232961 := by
  primality (cert := .witnesses [.lucas {root := 12, primeFactors := [2,5,7,13]}])

theorem pr233591 : Nat.Prime 233591 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,5,7,47,71]}])

theorem pr233713 : Nat.Prime 233713 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,541]}])

theorem pr234211 : Nat.Prime 234211 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,37,211]}])

theorem pr234319 : Nat.Prime 234319 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,7,797]}])

theorem pr234467 : Nat.Prime 234467 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,59,1987]},
    .lucas {root := 2, primeFactors := [2,3,331]}])

theorem pr234727 : Nat.Prime 234727 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,19,29,71]}])

theorem pr235871 : Nat.Prime 235871 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,5,103,229]}])

theorem pr235997 : Nat.Prime 235997 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,41,1439]},
    .lucas {root := 7, primeFactors := [2,719]}])

theorem pr236783 : Nat.Prime 236783 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,7,13,1301]},
    .lucas {root := 2, primeFactors := [2,5,13]}])

theorem pr236881 : Nat.Prime 236881 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,5,7,47]}])

theorem pr238081 : Nat.Prime 238081 := by
  primality (cert := .witnesses [.lucas {root := 22, primeFactors := [2,3,5,31]}])

theorem pr238529 : Nat.Prime 238529 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3727]},
    .lucas {root := 3, primeFactors := [2,3,23]}])

theorem pr238921 : Nat.Prime 238921 := by
  primality (cert := .witnesses [.lucas {root := 23, primeFactors := [2,3,5,11,181]}])

theorem pr239069 : Nat.Prime 239069 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,59,1013]}])

theorem pr240677 : Nat.Prime 240677 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,60169]},
    .lucas {root := 11, primeFactors := [2,3,23,109]}])

theorem pr241291 : Nat.Prime 241291 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,7,383]}])

theorem pr241559 : Nat.Prime 241559 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,120779]},
    .lucas {root := 2, primeFactors := [2,7,8627]},
    .lucas {root := 2, primeFactors := [2,19,227]}])

theorem pr241589 : Nat.Prime 241589 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,60397]},
    .lucas {root := 5, primeFactors := [2,3,7,719]}])

theorem pr241951 : Nat.Prime 241951 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,1613]},
    .lucas {root := 3, primeFactors := [2,13,31]}])

theorem pr241979 : Nat.Prime 241979 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,17,647]}])

theorem pr242999 : Nat.Prime 242999 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,7,17,1021]}])

theorem pr243391 : Nat.Prime 243391 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,7,19,61]}])

theorem pr244547 : Nat.Prime 244547 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,122273]},
    .lucas {root := 3, primeFactors := [2,3821]},
    .lucas {root := 3, primeFactors := [2,5,191]}])

theorem pr244589 : Nat.Prime 244589 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,47,1301]},
    .lucas {root := 2, primeFactors := [2,5,13]}])

theorem pr245977 : Nat.Prime 245977 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,37,277]}])

theorem pr246017 : Nat.Prime 246017 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,31]}])

theorem pr247439 : Nat.Prime 247439 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,123719]},
    .lucas {root := 7, primeFactors := [2,7,8837]},
    .lucas {root := 2, primeFactors := [2,47]}])

theorem pr247769 : Nat.Prime 247769 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,30971]},
    .lucas {root := 2, primeFactors := [2,5,19,163]}])

theorem pr249763 : Nat.Prime 249763 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,41627]},
    .lucas {root := 2, primeFactors := [2,13,1601]},
    .lucas {root := 3, primeFactors := [2,5]}])

theorem pr249863 : Nat.Prime 249863 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,271,461]}])

theorem pr250043 : Nat.Prime 250043 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13,59,163]}])

theorem pr250543 : Nat.Prime 250543 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,31,449]}])

theorem pr251233 : Nat.Prime 251233 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,2617]},
    .lucas {root := 5, primeFactors := [2,3,109]}])

theorem pr251677 : Nat.Prime 251677 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,6991]},
    .lucas {root := 6, primeFactors := [2,3,5,233]}])

theorem pr251887 : Nat.Prime 251887 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,41981]},
    .lucas {root := 2, primeFactors := [2,5,2099]},
    .lucas {root := 2, primeFactors := [2,1049]},
    .lucas {root := 3, primeFactors := [2,131]}])

theorem pr252827 : Nat.Prime 252827 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,18059]},
    .lucas {root := 2, primeFactors := [2,9029]},
    .lucas {root := 2, primeFactors := [2,37,61]}])

theorem pr253369 : Nat.Prime 253369 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,17,23]}])

theorem pr253871 : Nat.Prime 253871 := by
  primality (cert := .witnesses [.lucas {root := 14, primeFactors := [2,5,53,479]}])

theorem pr254179 : Nat.Prime 254179 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,523]}])

theorem pr254783 : Nat.Prime 254783 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,11,37,313]}])

theorem pr255137 : Nat.Prime 255137 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,7,17,67]}])

theorem pr255239 : Nat.Prime 255239 := by
  primality (cert := .witnesses [.lucas {root := 23, primeFactors := [2,17,7507]},
    .lucas {root := 2, primeFactors := [2,3,139]}])

theorem pr255679 : Nat.Prime 255679 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,43,991]}])

theorem pr257219 : Nat.Prime 257219 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13,761]}])

theorem pr258109 : Nat.Prime 258109 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,137,157]}])

theorem pr258127 : Nat.Prime 258127 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,11,3911]},
    .lucas {root := 13, primeFactors := [2,5,17,23]}])

theorem pr258233 : Nat.Prime 258233 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,13,191]}])

theorem pr258569 : Nat.Prime 258569 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,32321]},
    .lucas {root := 6, primeFactors := [2,5,101]}])

theorem pr258617 : Nat.Prime 258617 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,32327]},
    .lucas {root := 5, primeFactors := [2,7,2309]},
    .lucas {root := 2, primeFactors := [2,577]}])

theorem pr258779 : Nat.Prime 258779 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13,37,269]}])

theorem pr258959 : Nat.Prime 258959 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,7,53,349]}])

theorem pr259451 : Nat.Prime 259451 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,5189]},
    .lucas {root := 2, primeFactors := [2,1297]},
    .lucas {root := 10, primeFactors := [2,3]}])

theorem pr259453 : Nat.Prime 259453 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7207]},
    .lucas {root := 3, primeFactors := [2,3,1201]},
    .lucas {root := 11, primeFactors := [2,3,5]}])

theorem pr259537 : Nat.Prime 259537 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,5407]},
    .lucas {root := 3, primeFactors := [2,3,17,53]}])

theorem pr260483 : Nat.Prime 260483 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,130241]},
    .lucas {root := 3, primeFactors := [2,5,11,37]}])

theorem pr260969 : Nat.Prime 260969 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,32621]},
    .lucas {root := 3, primeFactors := [2,5,7,233]}])

theorem pr261017 : Nat.Prime 261017 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,59,79]}])

theorem pr261529 : Nat.Prime 261529 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,17,641]}])

theorem pr262541 : Nat.Prime 262541 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,13127]},
    .lucas {root := 5, primeFactors := [2,6563]},
    .lucas {root := 5, primeFactors := [2,17,193]}])

theorem pr263513 : Nat.Prime 263513 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,32939]},
    .lucas {root := 2, primeFactors := [2,43,383]}])

theorem pr263651 : Nat.Prime 263651 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,5273]},
    .lucas {root := 3, primeFactors := [2,659]}])

theorem pr264007 : Nat.Prime 264007 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,4889]},
    .lucas {root := 3, primeFactors := [2,13,47]}])

theorem pr264331 : Nat.Prime 264331 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,11,89]}])

theorem pr264443 : Nat.Prime 264443 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,19,6959]},
    .lucas {root := 7, primeFactors := [2,7,71]}])

theorem pr264487 : Nat.Prime 264487 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,17,2593]},
    .lucas {root := 7, primeFactors := [2,3]}])

theorem pr265543 : Nat.Prime 265543 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,44257]},
    .lucas {root := 5, primeFactors := [2,3,461]}])

theorem pr265987 : Nat.Prime 265987 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,2111]},
    .lucas {root := 7, primeFactors := [2,5,211]}])

theorem pr266359 : Nat.Prime 266359 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,103,431]}])

theorem pr266411 : Nat.Prime 266411 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,5,26641]},
    .lucas {root := 7, primeFactors := [2,3,5,37]}])

theorem pr266491 : Nat.Prime 266491 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,7,47]}])

theorem pr266599 : Nat.Prime 266599 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,4937]},
    .lucas {root := 3, primeFactors := [2,617]}])

theorem pr267403 : Nat.Prime 267403 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,41,1087]},
    .lucas {root := 3, primeFactors := [2,3,181]}])

theorem pr267469 : Nat.Prime 267469 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,31,719]}])

theorem pr267857 : Nat.Prime 267857 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,16741]},
    .lucas {root := 6, primeFactors := [2,3,5,31]}])

theorem pr268439 : Nat.Prime 268439 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,134219]},
    .lucas {root := 2, primeFactors := [2,7,9587]},
    .lucas {root := 2, primeFactors := [2,4793]},
    .lucas {root := 3, primeFactors := [2,599]}])

theorem pr268883 : Nat.Prime 268883 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,233,577]}])

theorem pr269089 : Nat.Prime 269089 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,2803]},
    .lucas {root := 2, primeFactors := [2,3,467]}])

theorem pr269231 : Nat.Prime 269231 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,5,13,19,109]}])

theorem pr269441 : Nat.Prime 269441 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,421]}])

theorem pr270239 : Nat.Prime 270239 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,135119]},
    .lucas {root := 17, primeFactors := [2,67559]},
    .lucas {root := 7, primeFactors := [2,17,1987]},
    .lucas {root := 2, primeFactors := [2,3,331]}])

theorem pr270967 : Nat.Prime 270967 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,45161]},
    .lucas {root := 3, primeFactors := [2,5,1129]},
    .lucas {root := 11, primeFactors := [2,3,47]}])

theorem pr272183 : Nat.Prime 272183 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,23,61,97]}])

theorem pr272407 : Nat.Prime 272407 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,83,547]}])

theorem pr272603 : Nat.Prime 272603 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,12391]},
    .lucas {root := 26, primeFactors := [2,3,5,7,59]}])

theorem pr272659 : Nat.Prime 272659 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,29,1567]},
    .lucas {root := 3, primeFactors := [2,3,29]}])

theorem pr272719 : Nat.Prime 272719 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,109,139]}])

theorem pr272999 : Nat.Prime 272999 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,11,12409]},
    .lucas {root := 7, primeFactors := [2,3,11,47]}])

theorem pr274951 : Nat.Prime 274951 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,13,47]}])

theorem pr275309 : Nat.Prime 275309 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,6257]},
    .lucas {root := 3, primeFactors := [2,17,23]}])

theorem pr275911 : Nat.Prime 275911 := by
  primality (cert := .witnesses [.lucas {root := 23, primeFactors := [2,3,5,17,541]}])

theorem pr276323 : Nat.Prime 276323 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,23,6007]},
    .lucas {root := 3, primeFactors := [2,3,7,11,13]}])

theorem pr276827 : Nat.Prime 276827 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,12583]},
    .lucas {root := 5, primeFactors := [2,3,233]}])

theorem pr277259 : Nat.Prime 277259 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,138629]},
    .lucas {root := 2, primeFactors := [2,7,4951]},
    .lucas {root := 6, primeFactors := [2,3,5,11]}])

theorem pr278071 : Nat.Prime 278071 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,13,23,31]}])

theorem pr278623 : Nat.Prime 278623 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,23,673]}])

theorem pr279541 : Nat.Prime 279541 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,1553]},
    .lucas {root := 3, primeFactors := [2,97]}])

theorem pr280031 : Nat.Prime 280031 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,5,41,683]}])

theorem pr280373 : Nat.Prime 280373 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,29,2417]},
    .lucas {root := 3, primeFactors := [2,151]}])

theorem pr280681 : Nat.Prime 280681 := by
  primality (cert := .witnesses [.lucas {root := 19, primeFactors := [2,3,5,2339]},
    .lucas {root := 2, primeFactors := [2,7,167]}])

theorem pr280697 : Nat.Prime 280697 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,13,2699]},
    .lucas {root := 2, primeFactors := [2,19,71]}])

theorem pr280751 : Nat.Prime 280751 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,5,1123]},
    .lucas {root := 2, primeFactors := [2,3,11,17]}])

theorem pr281291 : Nat.Prime 281291 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,23,1223]},
    .lucas {root := 5, primeFactors := [2,13,47]}])

theorem pr281797 : Nat.Prime 281797 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,23,1021]}])

theorem pr282307 : Nat.Prime 282307 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,47051]},
    .lucas {root := 2, primeFactors := [2,5,941]}])

theorem pr282661 : Nat.Prime 282661 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,5,7,673]}])

theorem pr282991 : Nat.Prime 282991 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,9433]},
    .lucas {root := 5, primeFactors := [2,3,131]}])

theorem pr283741 : Nat.Prime 283741 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,4729]},
    .lucas {root := 17, primeFactors := [2,3,197]}])

theorem pr283979 : Nat.Prime 283979 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,107,1327]},
    .lucas {root := 3, primeFactors := [2,3,13,17]}])

theorem pr284057 : Nat.Prime 284057 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,35507]},
    .lucas {root := 2, primeFactors := [2,41,433]}])

theorem pr284293 : Nat.Prime 284293 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,53,149]}])

theorem pr284489 : Nat.Prime 284489 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,43,827]}])

theorem pr284591 : Nat.Prime 284591 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,5,149,191]}])

theorem pr285521 : Nat.Prime 285521 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,43,83]}])

theorem pr285641 : Nat.Prime 285641 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,37,193]}])

theorem pr286367 : Nat.Prime 286367 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,131,1093]},
    .lucas {root := 5, primeFactors := [2,3,7,13]}])

theorem pr286519 : Nat.Prime 286519 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,17,53]}])

theorem pr287003 : Nat.Prime 287003 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,143501]},
    .lucas {root := 2, primeFactors := [2,5,7,41]}])

theorem pr287057 : Nat.Prime 287057 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,7,11,233]}])

theorem pr288413 : Nat.Prime 288413 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,72103]},
    .lucas {root := 6, primeFactors := [2,3,61,197]}])

theorem pr288539 : Nat.Prime 288539 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,89,1621]},
    .lucas {root := 2, primeFactors := [2,3,5]}])

theorem pr290393 : Nat.Prime 290393 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,36299]},
    .lucas {root := 2, primeFactors := [2,18149]},
    .lucas {root := 2, primeFactors := [2,13,349]}])

theorem pr291271 : Nat.Prime 291271 := by
  primality (cert := .witnesses [.lucas {root := 15, primeFactors := [2,3,5,7,19,73]}])

theorem pr292181 : Nat.Prime 292181 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,7,2087]},
    .lucas {root := 5, primeFactors := [2,7,149]}])

theorem pr293999 : Nat.Prime 293999 := by
  primality (cert := .witnesses [.lucas {root := 23, primeFactors := [2,17,8647]},
    .lucas {root := 3, primeFactors := [2,3,11,131]}])

theorem pr294277 : Nat.Prime 294277 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,137,179]}])

theorem pr294353 : Nat.Prime 294353 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,18397]},
    .lucas {root := 6, primeFactors := [2,3,7,73]}])

theorem pr294647 : Nat.Prime 294647 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,11,59,227]}])

theorem pr294989 : Nat.Prime 294989 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,29,2543]},
    .lucas {root := 5, primeFactors := [2,31,41]}])

theorem pr296027 : Nat.Prime 296027 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,148013]},
    .lucas {root := 2, primeFactors := [2,37003]},
    .lucas {root := 2, primeFactors := [2,3,7,881]}])

theorem pr296489 : Nat.Prime 296489 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,37061]},
    .lucas {root := 2, primeFactors := [2,5,17,109]}])

theorem pr296503 : Nat.Prime 296503 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,49417]},
    .lucas {root := 5, primeFactors := [2,3,29,71]}])

theorem pr297509 : Nat.Prime 297509 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,74377]},
    .lucas {root := 5, primeFactors := [2,3,1033]},
    .lucas {root := 5, primeFactors := [2,3,43]}])

theorem pr297523 : Nat.Prime 297523 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,16529]},
    .lucas {root := 3, primeFactors := [2,1033]},
    .lucas {root := 5, primeFactors := [2,3,43]}])

theorem pr298801 : Nat.Prime 298801 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,83]}])

theorem pr299401 : Nat.Prime 299401 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,3,5,499]}])

theorem pr299653 : Nat.Prime 299653 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,24971]},
    .lucas {root := 2, primeFactors := [2,5,11,227]}])

theorem pr300089 : Nat.Prime 300089 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,37511]},
    .lucas {root := 11, primeFactors := [2,5,11,31]}])

theorem pr300109 : Nat.Prime 300109 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,89,281]}])

theorem pr300187 : Nat.Prime 300187 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,17,109]}])

theorem pr301423 : Nat.Prime 301423 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,11,4567]},
    .lucas {root := 3, primeFactors := [2,3,761]}])

theorem pr301643 : Nat.Prime 301643 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,13711]},
    .lucas {root := 6, primeFactors := [2,3,5,457]}])

theorem pr303469 : Nat.Prime 303469 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,11,19]}])

theorem pr304937 : Nat.Prime 304937 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,47,811]}])

theorem pr304943 : Nat.Prime 304943 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,11,83,167]}])

theorem pr306049 : Nat.Prime 306049 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,797]}])

theorem pr306139 : Nat.Prime 306139 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,7,37,197]}])

theorem pr306149 : Nat.Prime 306149 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,76537]},
    .lucas {root := 5, primeFactors := [2,3,1063]},
    .lucas {root := 3, primeFactors := [2,3,59]}])

theorem pr306763 : Nat.Prime 306763 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,29,41,43]}])

theorem pr307067 : Nat.Prime 307067 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,153533]},
    .lucas {root := 2, primeFactors := [2,131,293]}])

theorem pr307687 : Nat.Prime 307687 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,19,2699]},
    .lucas {root := 2, primeFactors := [2,19,71]}])

theorem pr307733 : Nat.Prime 307733 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,107,719]}])

theorem pr308003 : Nat.Prime 308003 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,154001]},
    .lucas {root := 3, primeFactors := [2,5,7,11]}])

theorem pr309461 : Nat.Prime 309461 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,15473]},
    .lucas {root := 3, primeFactors := [2,967]}])

theorem pr309629 : Nat.Prime 309629 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,31,227]}])

theorem pr309731 : Nat.Prime 309731 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,47,659]}])

theorem pr309769 : Nat.Prime 309769 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,12907]},
    .lucas {root := 2, primeFactors := [2,3,239]}])

theorem pr311687 : Nat.Prime 311687 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,101,1543]},
    .lucas {root := 5, primeFactors := [2,3,257]}])

theorem pr311711 : Nat.Prime 311711 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,5,7,61,73]}])

theorem pr311963 : Nat.Prime 311963 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,22283]},
    .lucas {root := 2, primeFactors := [2,13,857]}])

theorem pr312371 : Nat.Prime 312371 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,31237]},
    .lucas {root := 6, primeFactors := [2,3,19,137]}])

theorem pr312677 : Nat.Prime 312677 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,13,859]}])

theorem pr312941 : Nat.Prime 312941 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,15647]},
    .lucas {root := 5, primeFactors := [2,7823]},
    .lucas {root := 5, primeFactors := [2,3911]},
    .lucas {root := 13, primeFactors := [2,5,17,23]}])

theorem pr313981 : Nat.Prime 313981 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,5233]},
    .lucas {root := 10, primeFactors := [2,3,109]}])

theorem pr314569 : Nat.Prime 314569 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,17,257]}])

theorem pr314851 : Nat.Prime 314851 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,2099]},
    .lucas {root := 2, primeFactors := [2,1049]},
    .lucas {root := 3, primeFactors := [2,131]}])

theorem pr315179 : Nat.Prime 315179 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,59,2671]},
    .lucas {root := 7, primeFactors := [2,3,5,89]}])

theorem pr315907 : Nat.Prime 315907 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,37,1423]},
    .lucas {root := 3, primeFactors := [2,3,79]}])

theorem pr316493 : Nat.Prime 316493 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,7193]},
    .lucas {root := 3, primeFactors := [2,29,31]}])

theorem pr316777 : Nat.Prime 316777 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,67,197]}])

theorem pr316801 : Nat.Prime 316801 := by
  primality (cert := .witnesses [.lucas {root := 31, primeFactors := [2,3,5,11]}])

theorem pr317353 : Nat.Prime 317353 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,7,1889]},
    .lucas {root := 3, primeFactors := [2,59]}])

theorem pr318443 : Nat.Prime 318443 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,89,1789]},
    .lucas {root := 6, primeFactors := [2,3,149]}])

theorem pr319183 : Nat.Prime 319183 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,53197]},
    .lucas {root := 2, primeFactors := [2,3,11,13,31]}])

theorem pr319733 : Nat.Prime 319733 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,19,601]}])

theorem pr321187 : Nat.Prime 321187 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,199,269]}])

theorem pr321577 : Nat.Prime 321577 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,13399]},
    .lucas {root := 3, primeFactors := [2,3,7,11,29]}])

theorem pr322009 : Nat.Prime 322009 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,13417]},
    .lucas {root := 5, primeFactors := [2,3,13,43]}])

theorem pr322433 : Nat.Prime 322433 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,11,229]}])

theorem pr322559 : Nat.Prime 322559 := by
  primality (cert := .witnesses [.lucas {root := 29, primeFactors := [2,17,53,179]}])

theorem pr323273 : Nat.Prime 323273 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,17,2377]},
    .lucas {root := 5, primeFactors := [2,3,11]}])

theorem pr323371 : Nat.Prime 323371 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,3593]},
    .lucas {root := 3, primeFactors := [2,449]}])

theorem pr324617 : Nat.Prime 324617 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,40577]},
    .lucas {root := 3, primeFactors := [2,317]}])

theorem pr326143 : Nat.Prime 326143 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,18119]},
    .lucas {root := 17, primeFactors := [2,9059]},
    .lucas {root := 2, primeFactors := [2,7,647]}])

theorem pr326251 : Nat.Prime 326251 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,29]}])

theorem pr326497 : Nat.Prime 326497 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,19,179]}])

theorem pr326633 : Nat.Prime 326633 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,40829]},
    .lucas {root := 2, primeFactors := [2,59,173]}])

theorem pr326999 : Nat.Prime 326999 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,7,23357]},
    .lucas {root := 2, primeFactors := [2,5839]},
    .lucas {root := 6, primeFactors := [2,3,7,139]}])

theorem pr327983 : Nat.Prime 327983 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,163991]},
    .lucas {root := 7, primeFactors := [2,5,23,31]}])

theorem pr328373 : Nat.Prime 328373 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,17,439]}])

theorem pr329471 : Nat.Prime 329471 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,5,47,701]}])

theorem pr330203 : Nat.Prime 330203 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,107,1543]},
    .lucas {root := 5, primeFactors := [2,3,257]}])

theorem pr330643 : Nat.Prime 330643 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,13,157]}])

theorem pr330689 : Nat.Prime 330689 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5167]},
    .lucas {root := 6, primeFactors := [2,3,7,41]}])

theorem pr332273 : Nat.Prime 332273 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,19,1093]},
    .lucas {root := 5, primeFactors := [2,3,7,13]}])

theorem pr332791 : Nat.Prime 332791 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,11093]},
    .lucas {root := 2, primeFactors := [2,47,59]}])

theorem pr334043 : Nat.Prime 334043 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,167021]},
    .lucas {root := 2, primeFactors := [2,5,7,1193]},
    .lucas {root := 3, primeFactors := [2,149]}])

theorem pr335009 : Nat.Prime 335009 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,19,29]}])

theorem pr335383 : Nat.Prime 335383 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,55897]},
    .lucas {root := 5, primeFactors := [2,3,17,137]}])

theorem pr335821 : Nat.Prime 335821 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,5,29,193]}])

theorem pr336989 : Nat.Prime 336989 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,84247]},
    .lucas {root := 5, primeFactors := [2,3,19,739]}])

theorem pr339539 : Nat.Prime 339539 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,169769]},
    .lucas {root := 3, primeFactors := [2,21221]},
    .lucas {root := 2, primeFactors := [2,5,1061]},
    .lucas {root := 2, primeFactors := [2,5,53]}])

theorem pr339817 : Nat.Prime 339817 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,14159]},
    .lucas {root := 13, primeFactors := [2,7079]},
    .lucas {root := 7, primeFactors := [2,3539]},
    .lucas {root := 2, primeFactors := [2,29,61]}])

theorem pr340447 : Nat.Prime 340447 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,23,2467]},
    .lucas {root := 2, primeFactors := [2,3,137]}])

theorem pr340477 : Nat.Prime 340477 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,17,1669]},
    .lucas {root := 2, primeFactors := [2,3,139]}])

theorem pr341057 : Nat.Prime 341057 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,73]}])

theorem pr341321 : Nat.Prime 341321 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,7,23,53]}])

theorem pr341641 : Nat.Prime 341641 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,13,73]}])

theorem pr342833 : Nat.Prime 342833 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,3061]},
    .lucas {root := 6, primeFactors := [2,3,5,17]}])

theorem pr342847 : Nat.Prime 342847 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,907]}])

theorem pr343489 : Nat.Prime 343489 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,1789]},
    .lucas {root := 6, primeFactors := [2,3,149]}])

theorem pr343823 : Nat.Prime 343823 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,353,487]}])

theorem pr344843 : Nat.Prime 344843 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,172421]},
    .lucas {root := 2, primeFactors := [2,5,37,233]}])

theorem pr345923 : Nat.Prime 345923 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,257,673]}])

theorem pr346421 : Nat.Prime 346421 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,17321]},
    .lucas {root := 3, primeFactors := [2,5,433]}])

theorem pr346721 : Nat.Prime 346721 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,11,197]}])

theorem pr347057 : Nat.Prime 347057 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,109,199]}])

theorem pr347587 : Nat.Prime 347587 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,19,3049]},
    .lucas {root := 11, primeFactors := [2,3,127]}])

theorem pr348463 : Nat.Prime 348463 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,239]}])

theorem pr349567 : Nat.Prime 349567 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,7,29,41]}])

theorem pr349871 : Nat.Prime 349871 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,5,59,593]}])

theorem pr350179 : Nat.Prime 350179 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,58363]},
    .lucas {root := 2, primeFactors := [2,3,71,137]}])

theorem pr350257 : Nat.Prime 350257 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,7297]},
    .lucas {root := 5, primeFactors := [2,3,19]}])

theorem pr351863 : Nat.Prime 351863 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,7,41,613]}])

theorem pr352043 : Nat.Prime 352043 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,176021]},
    .lucas {root := 2, primeFactors := [2,5,13,677]}])

theorem pr352711 : Nat.Prime 352711 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,3919]},
    .lucas {root := 3, primeFactors := [2,3,653]}])

theorem pr352813 : Nat.Prime 352813 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,29401]},
    .lucas {root := 13, primeFactors := [2,3,5,7]}])

theorem pr353179 : Nat.Prime 353179 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,7,2803]},
    .lucas {root := 2, primeFactors := [2,3,467]}])

theorem pr353329 : Nat.Prime 353329 := by
  primality (cert := .witnesses [.lucas {root := 26, primeFactors := [2,3,17,433]}])

theorem pr353627 : Nat.Prime 353627 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,13,29,67]}])

theorem pr355559 : Nat.Prime 355559 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,7,109,233]}])

theorem pr356959 : Nat.Prime 356959 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,2833]},
    .lucas {root := 5, primeFactors := [2,3,59]}])

theorem pr357583 : Nat.Prime 357583 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,61,977]}])

theorem pr357703 : Nat.Prime 357703 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,59617]},
    .lucas {root := 7, primeFactors := [2,3,23]}])

theorem pr358201 : Nat.Prime 358201 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,5,199]}])

theorem pr359153 : Nat.Prime 359153 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,22447]},
    .lucas {root := 3, primeFactors := [2,3,29,43]}])

theorem pr359713 : Nat.Prime 359713 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,1249]},
    .lucas {root := 7, primeFactors := [2,3,13]}])

theorem pr359837 : Nat.Prime 359837 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,89959]},
    .lucas {root := 3, primeFactors := [2,3,11,29,47]}])

theorem pr359897 : Nat.Prime 359897 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,44987]},
    .lucas {root := 2, primeFactors := [2,83,271]}])

theorem pr360037 : Nat.Prime 360037 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,73,137]}])

theorem pr360511 : Nat.Prime 360511 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,61,197]}])

theorem pr360593 : Nat.Prime 360593 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,31,727]}])

theorem pr360959 : Nat.Prime 360959 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,13,13883]},
    .lucas {root := 2, primeFactors := [2,11,631]}])

theorem pr360977 : Nat.Prime 360977 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,11,293]}])

theorem pr361271 : Nat.Prime 361271 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,5,7,13,397]}])

theorem pr361327 : Nat.Prime 361327 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,1229]},
    .lucas {root := 2, primeFactors := [2,307]}])

theorem pr361463 : Nat.Prime 361463 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,180731]},
    .lucas {root := 2, primeFactors := [2,5,11,31,53]}])

theorem pr362449 : Nat.Prime 362449 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,839]}])

theorem pr362629 : Nat.Prime 362629 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,1439]},
    .lucas {root := 7, primeFactors := [2,719]}])

theorem pr362977 : Nat.Prime 362977 := by
  primality (cert := .witnesses [.lucas {root := 15, primeFactors := [2,3,19,199]}])

theorem pr365627 : Nat.Prime 365627 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,182813]},
    .lucas {root := 2, primeFactors := [2,7,6529]},
    .lucas {root := 7, primeFactors := [2,3,17]}])

theorem pr367501 : Nat.Prime 367501 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,7]}])

theorem pr368453 : Nat.Prime 368453 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,13159]},
    .lucas {root := 3, primeFactors := [2,3,17,43]}])

theorem pr368539 : Nat.Prime 368539 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,239,257]}])

theorem pr369023 : Nat.Prime 369023 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,184511]},
    .lucas {root := 13, primeFactors := [2,5,18451]},
    .lucas {root := 3, primeFactors := [2,3,5,41]}])

theorem pr369169 : Nat.Prime 369169 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,7691]},
    .lucas {root := 2, primeFactors := [2,5,769]}])

theorem pr369469 : Nat.Prime 369469 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,11,311]}])

theorem pr370619 : Nat.Prime 370619 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,185309]},
    .lucas {root := 2, primeFactors := [2,46327]},
    .lucas {root := 3, primeFactors := [2,3,7,1103]},
    .lucas {root := 5, primeFactors := [2,19,29]}])

theorem pr370631 : Nat.Prime 370631 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,5,13,2851]},
    .lucas {root := 2, primeFactors := [2,3,5,19]}])

theorem pr371633 : Nat.Prime 371633 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,23227]},
    .lucas {root := 3, primeFactors := [2,3,7,79]}])

theorem pr372607 : Nat.Prime 372607 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,13,17,281]}])

theorem pr374287 : Nat.Prime 374287 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,11,53,107]}])

theorem pr375227 : Nat.Prime 375227 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,163,1151]},
    .lucas {root := 17, primeFactors := [2,5,23]}])

theorem pr375373 : Nat.Prime 375373 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,10427]},
    .lucas {root := 2, primeFactors := [2,13,401]}])

theorem pr375569 : Nat.Prime 375569 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,23473]},
    .lucas {root := 5, primeFactors := [2,3,163]}])

theorem pr375787 : Nat.Prime 375787 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,6959]},
    .lucas {root := 7, primeFactors := [2,7,71]}])

theorem pr376297 : Nat.Prime 376297 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,15679]},
    .lucas {root := 11, primeFactors := [2,3,13,67]}])

theorem pr376949 : Nat.Prime 376949 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,13,659]}])

theorem pr377183 : Nat.Prime 377183 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,13,89,163]}])

theorem pr378941 : Nat.Prime 378941 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,18947]},
    .lucas {root := 2, primeFactors := [2,9473]},
    .lucas {root := 3, primeFactors := [2,37]}])

theorem pr379081 : Nat.Prime 379081 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,13]}])

theorem pr381371 : Nat.Prime 381371 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,11,3467]},
    .lucas {root := 2, primeFactors := [2,1733]},
    .lucas {root := 2, primeFactors := [2,433]}])

theorem pr381533 : Nat.Prime 381533 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,95383]},
    .lucas {root := 3, primeFactors := [2,3,7,757]}])

theorem pr381911 : Nat.Prime 381911 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,5,181,211]}])

theorem pr382331 : Nat.Prime 382331 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,13,17,173]}])

theorem pr382553 : Nat.Prime 382553 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,47819]},
    .lucas {root := 2, primeFactors := [2,23909]},
    .lucas {root := 2, primeFactors := [2,43,139]}])

theorem pr382939 : Nat.Prime 382939 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,63823]},
    .lucas {root := 3, primeFactors := [2,3,11,967]}])

theorem pr384779 : Nat.Prime 384779 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,17,11317]},
    .lucas {root := 2, primeFactors := [2,3,23,41]}])

theorem pr385831 : Nat.Prime 385831 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,1429]},
    .lucas {root := 6, primeFactors := [2,3,7,17]}])

theorem pr385991 : Nat.Prime 385991 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,5,11,29]}])

theorem pr385997 : Nat.Prime 385997 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13,571]}])

theorem pr386159 : Nat.Prime 386159 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,53,3643]},
    .lucas {root := 2, primeFactors := [2,3,607]}])

theorem pr386719 : Nat.Prime 386719 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,64453]},
    .lucas {root := 2, primeFactors := [2,3,41,131]}])

theorem pr387227 : Nat.Prime 387227 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,17,1627]},
    .lucas {root := 3, primeFactors := [2,3,271]}])

theorem pr387433 : Nat.Prime 387433 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,5381]},
    .lucas {root := 3, primeFactors := [2,5,269]}])

theorem pr387683 : Nat.Prime 387683 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,193841]},
    .lucas {root := 11, primeFactors := [2,5,2423]},
    .lucas {root := 5, primeFactors := [2,7,173]}])

theorem pr387853 : Nat.Prime 387853 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,32321]},
    .lucas {root := 6, primeFactors := [2,5,101]}])

theorem pr388009 : Nat.Prime 388009 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,17,317]}])

theorem pr388369 : Nat.Prime 388369 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,29,31]}])

theorem pr389041 : Nat.Prime 389041 := by
  primality (cert := .witnesses [.lucas {root := 31, primeFactors := [2,3,5,1621]},
    .lucas {root := 2, primeFactors := [2,3,5]}])

theorem pr390161 : Nat.Prime 390161 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,4877]},
    .lucas {root := 2, primeFactors := [2,23,53]}])

theorem pr391753 : Nat.Prime 391753 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,5441]},
    .lucas {root := 3, primeFactors := [2,5,17]}])

theorem pr392251 : Nat.Prime 392251 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,523]}])

theorem pr392663 : Nat.Prime 392663 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,196331]},
    .lucas {root := 2, primeFactors := [2,5,29,677]}])

theorem pr393143 : Nat.Prime 393143 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,17,31,373]}])

theorem pr393557 : Nat.Prime 393557 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,98389]},
    .lucas {root := 2, primeFactors := [2,3,911]}])

theorem pr394153 : Nat.Prime 394153 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,11,1493]},
    .lucas {root := 2, primeFactors := [2,373]}])

theorem pr394223 : Nat.Prime 394223 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,439,449]}])

theorem pr396001 : Nat.Prime 396001 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,5,11]}])

theorem pr397489 : Nat.Prime 397489 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,3,7,13]}])

theorem pr397751 : Nat.Prime 397751 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,5,37,43]}])

theorem pr398053 : Nat.Prime 398053 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,11057]},
    .lucas {root := 3, primeFactors := [2,691]}])

theorem pr398077 : Nat.Prime 398077 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,677]}])

theorem pr398213 : Nat.Prime 398213 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,113,881]}])

theorem pr398353 : Nat.Prime 398353 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,43,193]}])

theorem pr399389 : Nat.Prime 399389 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,29,313]}])

theorem pr399523 : Nat.Prime 399523 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,66587]},
    .lucas {root := 2, primeFactors := [2,13,197]}])

theorem pr401669 : Nat.Prime 401669 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,100417]},
    .lucas {root := 5, primeFactors := [2,3,523]}])

theorem pr402343 : Nat.Prime 402343 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,67057]},
    .lucas {root := 5, primeFactors := [2,3,11,127]}])

theorem pr402851 : Nat.Prime 402851 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,7,1151]},
    .lucas {root := 17, primeFactors := [2,5,23]}])

theorem pr402991 : Nat.Prime 402991 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,7,19,101]}])

theorem pr404713 : Nat.Prime 404713 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,7,11,73]}])

theorem pr404849 : Nat.Prime 404849 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,25303]},
    .lucas {root := 3, primeFactors := [2,3,4217]},
    .lucas {root := 3, primeFactors := [2,17,31]}])

theorem pr405373 : Nat.Prime 405373 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,11,37,83]}])

theorem pr405817 : Nat.Prime 405817 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,37,457]}])

theorem pr405871 : Nat.Prime 405871 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,83,163]}])

theorem pr406633 : Nat.Prime 406633 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,16943]},
    .lucas {root := 5, primeFactors := [2,43,197]}])

theorem pr407047 : Nat.Prime 407047 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,179,379]}])

theorem pr407119 : Nat.Prime 407119 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,67853]},
    .lucas {root := 2, primeFactors := [2,16963]},
    .lucas {root := 2, primeFactors := [2,3,11,257]}])

theorem pr407471 : Nat.Prime 407471 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,5,7,5821]},
    .lucas {root := 6, primeFactors := [2,3,5,97]}])

theorem pr409261 : Nat.Prime 409261 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,19,359]}])

theorem pr410173 : Nat.Prime 410173 := by
  primality (cert := .witnesses [.lucas {root := 14, primeFactors := [2,3,7,19,257]}])

theorem pr410341 : Nat.Prime 410341 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,7,977]}])

theorem pr410749 : Nat.Prime 410749 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,13,2633]},
    .lucas {root := 3, primeFactors := [2,7,47]}])

theorem pr411101 : Nat.Prime 411101 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,4111]},
    .lucas {root := 12, primeFactors := [2,3,5,137]}])

theorem pr412037 : Nat.Prime 412037 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,239,431]}])

theorem pr412831 : Nat.Prime 412831 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,11,139]}])

theorem pr414157 : Nat.Prime 414157 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,34513]},
    .lucas {root := 11, primeFactors := [2,3,719]}])

theorem pr415469 : Nat.Prime 415469 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,103867]},
    .lucas {root := 2, primeFactors := [2,3,7,2473]},
    .lucas {root := 5, primeFactors := [2,3,103]}])

theorem pr417097 : Nat.Prime 417097 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,1931]},
    .lucas {root := 2, primeFactors := [2,5,193]}])

theorem pr417631 : Nat.Prime 417631 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,5,13921]},
    .lucas {root := 7, primeFactors := [2,3,5,29]}])

theorem pr417931 : Nat.Prime 417931 := by
  primality (cert := .witnesses [.lucas {root := 14, primeFactors := [2,3,5,13931]},
    .lucas {root := 2, primeFactors := [2,5,7,199]}])

theorem pr418069 : Nat.Prime 418069 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,79]}])

theorem pr418813 : Nat.Prime 418813 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,17,2053]},
    .lucas {root := 2, primeFactors := [2,3,19]}])

theorem pr420001 : Nat.Prime 420001 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,5,7]}])

theorem pr420349 : Nat.Prime 420349 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,23,1523]},
    .lucas {root := 2, primeFactors := [2,761]}])

theorem pr420599 : Nat.Prime 420599 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,210299]},
    .lucas {root := 2, primeFactors := [2,11,79]}])

theorem pr421891 : Nat.Prime 421891 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,7,41]}])

theorem pr423707 : Nat.Prime 423707 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,23,61,151]}])

theorem pr423859 : Nat.Prime 423859 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,41,1723]},
    .lucas {root := 3, primeFactors := [2,3,7,41]}])

theorem pr425857 : Nat.Prime 425857 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,1109]},
    .lucas {root := 2, primeFactors := [2,277]}])

theorem pr425869 : Nat.Prime 425869 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,23,1543]},
    .lucas {root := 5, primeFactors := [2,3,257]}])

theorem pr427283 : Nat.Prime 427283 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,213641]},
    .lucas {root := 3, primeFactors := [2,5,7,109]}])

theorem pr427997 : Nat.Prime 427997 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,67,1597]},
    .lucas {root := 11, primeFactors := [2,3,7,19]}])

theorem pr429271 : Nat.Prime 429271 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,41,349]}])

theorem pr429349 : Nat.Prime 429349 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,37,967]}])

theorem pr429899 : Nat.Prime 429899 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,30707]},
    .lucas {root := 2, primeFactors := [2,13,1181]},
    .lucas {root := 7, primeFactors := [2,5,59]}])

theorem pr430057 : Nat.Prime 430057 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,11,181]}])

theorem pr430259 : Nat.Prime 430259 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,43,5003]},
    .lucas {root := 2, primeFactors := [2,41,61]}])

end DC1429
