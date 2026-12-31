import Mathlib
namespace DC1429

theorem pr213613 : Nat.Prime 213613 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,2543]},
    .lucas {root := 5, primeFactors := [2,31,41]}])

theorem pr214457 : Nat.Prime 214457 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,11,2437]},
    .lucas {root := 2, primeFactors := [2,3,7,29]}])

theorem pr215443 : Nat.Prime 215443 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,11969]},
    .lucas {root := 3, primeFactors := [2,11,17]}])

theorem pr215863 : Nat.Prime 215863 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,35977]},
    .lucas {root := 10, primeFactors := [2,3,1499]},
    .lucas {root := 2, primeFactors := [2,7,107]}])

theorem pr217309 : Nat.Prime 217309 := by
  primality (cert := .witnesses [.lucas {root := 14, primeFactors := [2,3,7,13,199]}])

theorem pr217781 : Nat.Prime 217781 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,10889]},
    .lucas {root := 3, primeFactors := [2,1361]},
    .lucas {root := 3, primeFactors := [2,5,17]}])

theorem pr218171 : Nat.Prime 218171 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,21817]},
    .lucas {root := 7, primeFactors := [2,3,101]}])

theorem pr220553 : Nat.Prime 220553 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,19,1451]},
    .lucas {root := 2, primeFactors := [2,5,29]}])

theorem pr221203 : Nat.Prime 221203 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,12289]},
    .lucas {root := 11, primeFactors := [2,3]}])

theorem pr221401 : Nat.Prime 221401 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,41]}])

theorem pr222587 : Nat.Prime 222587 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,13,1223]},
    .lucas {root := 5, primeFactors := [2,13,47]}])

theorem pr223099 : Nat.Prime 223099 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,19,103]}])

theorem pr223529 : Nat.Prime 223529 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,27941]},
    .lucas {root := 2, primeFactors := [2,5,11,127]}])

theorem pr223637 : Nat.Prime 223637 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,163]}])

theorem pr224897 : Nat.Prime 224897 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,251]}])

theorem pr224921 : Nat.Prime 224921 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,5623]},
    .lucas {root := 5, primeFactors := [2,3,937]}])

theorem pr225299 : Nat.Prime 225299 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,127,887]}])

theorem pr225581 : Nat.Prime 225581 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,11279]},
    .lucas {root := 7, primeFactors := [2,5639]},
    .lucas {root := 7, primeFactors := [2,2819]},
    .lucas {root := 2, primeFactors := [2,1409]},
    .lucas {root := 3, primeFactors := [2,11]}])

theorem pr225949 : Nat.Prime 225949 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,19,991]}])

theorem pr226007 : Nat.Prime 226007 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,11,10273]},
    .lucas {root := 10, primeFactors := [2,3,107]}])

theorem pr226313 : Nat.Prime 226313 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,28289]},
    .lucas {root := 6, primeFactors := [2,13,17]}])

theorem pr226433 : Nat.Prime 226433 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,29,61]}])

theorem pr227053 : Nat.Prime 227053 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,17,53]}])

theorem pr227653 : Nat.Prime 227653 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,61,311]}])

theorem pr227729 : Nat.Prime 227729 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,43,331]}])

theorem pr228131 : Nat.Prime 228131 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,7,3259]},
    .lucas {root := 3, primeFactors := [2,3,181]}])

theorem pr228457 : Nat.Prime 228457 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,19,167]}])

theorem pr229849 : Nat.Prime 229849 := by
  primality (cert := .witnesses [.lucas {root := 23, primeFactors := [2,3,61,157]}])

theorem pr230761 : Nat.Prime 230761 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,5,641]}])

theorem pr231571 : Nat.Prime 231571 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,31,83]}])

theorem pr232961 : Nat.Prime 232961 := by
  primality (cert := .witnesses [.lucas {root := 12, primeFactors := [2,5,7,13]}])

theorem pr233551 : Nat.Prime 233551 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,173]}])

theorem pr234211 : Nat.Prime 234211 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,37,211]}])

theorem pr234467 : Nat.Prime 234467 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,59,1987]},
    .lucas {root := 2, primeFactors := [2,3,331]}])

theorem pr234589 : Nat.Prime 234589 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,113,173]}])

theorem pr236129 : Nat.Prime 236129 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,47,157]}])

theorem pr236771 : Nat.Prime 236771 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,23677]},
    .lucas {root := 5, primeFactors := [2,3,1973]},
    .lucas {root := 2, primeFactors := [2,17,29]}])

theorem pr236881 : Nat.Prime 236881 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,5,7,47]}])

theorem pr237019 : Nat.Prime 237019 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,39503]},
    .lucas {root := 5, primeFactors := [2,19751]},
    .lucas {root := 7, primeFactors := [2,5,79]}])

theorem pr237143 : Nat.Prime 237143 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,118571]},
    .lucas {root := 2, primeFactors := [2,5,71,167]}])

theorem pr238439 : Nat.Prime 238439 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,29,4111]},
    .lucas {root := 12, primeFactors := [2,3,5,137]}])

theorem pr238877 : Nat.Prime 238877 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,61,89]}])

theorem pr239857 : Nat.Prime 239857 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,19,263]}])

theorem pr241589 : Nat.Prime 241589 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,60397]},
    .lucas {root := 5, primeFactors := [2,3,7,719]}])

theorem pr242521 : Nat.Prime 242521 := by
  primality (cert := .witnesses [.lucas {root := 14, primeFactors := [2,3,5,43,47]}])

theorem pr242999 : Nat.Prime 242999 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,7,17,1021]}])

theorem pr243391 : Nat.Prime 243391 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,7,19,61]}])

theorem pr244219 : Nat.Prime 244219 := by
  primality (cert := .witnesses [.lucas {root := 14, primeFactors := [2,3,13,31,101]}])

theorem pr244297 : Nat.Prime 244297 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,13,29]}])

theorem pr244411 : Nat.Prime 244411 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,8147]},
    .lucas {root := 2, primeFactors := [2,4073]},
    .lucas {root := 3, primeFactors := [2,509]}])

theorem pr244547 : Nat.Prime 244547 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,122273]},
    .lucas {root := 3, primeFactors := [2,3821]},
    .lucas {root := 3, primeFactors := [2,5,191]}])

theorem pr244589 : Nat.Prime 244589 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,47,1301]},
    .lucas {root := 2, primeFactors := [2,5,13]}])

theorem pr244813 : Nat.Prime 244813 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,23,887]}])

theorem pr245977 : Nat.Prime 245977 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,37,277]}])

theorem pr246343 : Nat.Prime 246343 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,41057]},
    .lucas {root := 3, primeFactors := [2,1283]},
    .lucas {root := 2, primeFactors := [2,641]}])

theorem pr246919 : Nat.Prime 246919 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,5879]},
    .lucas {root := 11, primeFactors := [2,2939]},
    .lucas {root := 2, primeFactors := [2,13,113]}])

theorem pr247073 : Nat.Prime 247073 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,1103]},
    .lucas {root := 5, primeFactors := [2,19,29]}])

theorem pr247439 : Nat.Prime 247439 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,123719]},
    .lucas {root := 7, primeFactors := [2,7,8837]},
    .lucas {root := 2, primeFactors := [2,47]}])

theorem pr248609 : Nat.Prime 248609 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,17,457]}])

theorem pr249037 : Nat.Prime 249037 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,20753]},
    .lucas {root := 3, primeFactors := [2,1297]},
    .lucas {root := 10, primeFactors := [2,3]}])

theorem pr249727 : Nat.Prime 249727 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,41621]},
    .lucas {root := 3, primeFactors := [2,5,2081]},
    .lucas {root := 3, primeFactors := [2,5,13]}])

theorem pr250501 : Nat.Prime 250501 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,167]}])

theorem pr251197 : Nat.Prime 251197 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,11,173]}])

theorem pr251233 : Nat.Prime 251233 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,2617]},
    .lucas {root := 5, primeFactors := [2,3,109]}])

theorem pr251677 : Nat.Prime 251677 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,6991]},
    .lucas {root := 6, primeFactors := [2,3,5,233]}])

theorem pr251831 : Nat.Prime 251831 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,5,25183]},
    .lucas {root := 5, primeFactors := [2,3,1399]},
    .lucas {root := 13, primeFactors := [2,3,233]}])

theorem pr252037 : Nat.Prime 252037 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7001]},
    .lucas {root := 3, primeFactors := [2,5,7]}])

theorem pr252827 : Nat.Prime 252827 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,18059]},
    .lucas {root := 2, primeFactors := [2,9029]},
    .lucas {root := 2, primeFactors := [2,37,61]}])

theorem pr252881 : Nat.Prime 252881 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,29,109]}])

theorem pr256643 : Nat.Prime 256643 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,128321]},
    .lucas {root := 3, primeFactors := [2,5,401]}])

theorem pr257069 : Nat.Prime 257069 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,9181]},
    .lucas {root := 2, primeFactors := [2,3,5,17]}])

theorem pr258113 : Nat.Prime 258113 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,37,109]}])

theorem pr258959 : Nat.Prime 258959 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,7,53,349]}])

theorem pr259537 : Nat.Prime 259537 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,5407]},
    .lucas {root := 3, primeFactors := [2,3,17,53]}])

theorem pr260441 : Nat.Prime 260441 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,17,383]}])

theorem pr260483 : Nat.Prime 260483 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,130241]},
    .lucas {root := 3, primeFactors := [2,5,11,37]}])

theorem pr261223 : Nat.Prime 261223 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,13,17,197]}])

theorem pr261791 : Nat.Prime 261791 := by
  primality (cert := .witnesses [.lucas {root := 19, primeFactors := [2,5,47,557]}])

theorem pr262231 : Nat.Prime 262231 := by
  primality (cert := .witnesses [.lucas {root := 12, primeFactors := [2,3,5,8741]},
    .lucas {root := 2, primeFactors := [2,5,19,23]}])

theorem pr262321 : Nat.Prime 262321 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,5,1093]},
    .lucas {root := 5, primeFactors := [2,3,7,13]}])

theorem pr262391 : Nat.Prime 262391 := by
  primality (cert := .witnesses [.lucas {root := 19, primeFactors := [2,5,19,1381]},
    .lucas {root := 2, primeFactors := [2,3,5,23]}])

theorem pr263167 : Nat.Prime 263167 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,23,1907]},
    .lucas {root := 2, primeFactors := [2,953]}])

theorem pr263651 : Nat.Prime 263651 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,5273]},
    .lucas {root := 3, primeFactors := [2,659]}])

theorem pr264007 : Nat.Prime 264007 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,4889]},
    .lucas {root := 3, primeFactors := [2,13,47]}])

theorem pr264443 : Nat.Prime 264443 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,19,6959]},
    .lucas {root := 7, primeFactors := [2,7,71]}])

theorem pr264487 : Nat.Prime 264487 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,17,2593]},
    .lucas {root := 7, primeFactors := [2,3]}])

theorem pr265543 : Nat.Prime 265543 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,44257]},
    .lucas {root := 5, primeFactors := [2,3,461]}])

theorem pr265561 : Nat.Prime 265561 := by
  primality (cert := .witnesses [.lucas {root := 22, primeFactors := [2,3,5,2213]},
    .lucas {root := 2, primeFactors := [2,7,79]}])

theorem pr265619 : Nat.Prime 265619 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,59,2251]},
    .lucas {root := 7, primeFactors := [2,3,5]}])

theorem pr265987 : Nat.Prime 265987 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,2111]},
    .lucas {root := 7, primeFactors := [2,5,211]}])

theorem pr266359 : Nat.Prime 266359 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,103,431]}])

theorem pr266633 : Nat.Prime 266633 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,33329]},
    .lucas {root := 3, primeFactors := [2,2083]},
    .lucas {root := 2, primeFactors := [2,3,347]}])

theorem pr267403 : Nat.Prime 267403 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,41,1087]},
    .lucas {root := 3, primeFactors := [2,3,181]}])

theorem pr267469 : Nat.Prime 267469 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,31,719]}])

theorem pr267857 : Nat.Prime 267857 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,16741]},
    .lucas {root := 6, primeFactors := [2,3,5,31]}])

theorem pr268781 : Nat.Prime 268781 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,89,151]}])

theorem pr269231 : Nat.Prime 269231 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,5,13,19,109]}])

theorem pr270239 : Nat.Prime 270239 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,135119]},
    .lucas {root := 17, primeFactors := [2,67559]},
    .lucas {root := 7, primeFactors := [2,17,1987]},
    .lucas {root := 2, primeFactors := [2,3,331]}])

theorem pr270679 : Nat.Prime 270679 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,197,229]}])

theorem pr270749 : Nat.Prime 270749 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,113,599]}])

theorem pr272053 : Nat.Prime 272053 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,11,229]}])

theorem pr272407 : Nat.Prime 272407 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,83,547]}])

theorem pr272603 : Nat.Prime 272603 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,12391]},
    .lucas {root := 26, primeFactors := [2,3,5,7,59]}])

theorem pr272659 : Nat.Prime 272659 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,29,1567]},
    .lucas {root := 3, primeFactors := [2,3,29]}])

theorem pr272693 : Nat.Prime 272693 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,9739]},
    .lucas {root := 3, primeFactors := [2,3,541]}])

theorem pr272719 : Nat.Prime 272719 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,109,139]}])

theorem pr274223 : Nat.Prime 274223 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,13,53,199]}])

theorem pr275911 : Nat.Prime 275911 := by
  primality (cert := .witnesses [.lucas {root := 23, primeFactors := [2,3,5,17,541]}])

theorem pr275929 : Nat.Prime 275929 := by
  primality (cert := .witnesses [.lucas {root := 21, primeFactors := [2,3,11497]},
    .lucas {root := 7, primeFactors := [2,3,479]}])

theorem pr276323 : Nat.Prime 276323 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,23,6007]},
    .lucas {root := 3, primeFactors := [2,3,7,11,13]}])

theorem pr277411 : Nat.Prime 277411 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,7,1321]},
    .lucas {root := 13, primeFactors := [2,3,5,11]}])

theorem pr278227 : Nat.Prime 278227 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,13,29,41]}])

theorem pr279127 : Nat.Prime 279127 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,1723]},
    .lucas {root := 3, primeFactors := [2,3,7,41]}])

theorem pr279481 : Nat.Prime 279481 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,5,17,137]}])

theorem pr280627 : Nat.Prime 280627 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,46771]},
    .lucas {root := 2, primeFactors := [2,3,5,1559]},
    .lucas {root := 19, primeFactors := [2,19,41]}])

theorem pr280681 : Nat.Prime 280681 := by
  primality (cert := .witnesses [.lucas {root := 19, primeFactors := [2,3,5,2339]},
    .lucas {root := 2, primeFactors := [2,7,167]}])

theorem pr280697 : Nat.Prime 280697 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,13,2699]},
    .lucas {root := 2, primeFactors := [2,19,71]}])

theorem pr281893 : Nat.Prime 281893 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,13,139]}])

theorem pr282439 : Nat.Prime 282439 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,13,17,71]}])

theorem pr283741 : Nat.Prime 283741 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,4729]},
    .lucas {root := 17, primeFactors := [2,3,197]}])

theorem pr284293 : Nat.Prime 284293 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,53,149]}])

theorem pr285031 : Nat.Prime 285031 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,3167]},
    .lucas {root := 5, primeFactors := [2,1583]},
    .lucas {root := 5, primeFactors := [2,7,113]}])

theorem pr285521 : Nat.Prime 285521 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,43,83]}])

theorem pr285707 : Nat.Prime 285707 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,23,6211]},
    .lucas {root := 2, primeFactors := [2,3,5,23]}])

theorem pr286453 : Nat.Prime 286453 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,73,109]}])

theorem pr287003 : Nat.Prime 287003 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,143501]},
    .lucas {root := 2, primeFactors := [2,5,7,41]}])

theorem pr287057 : Nat.Prime 287057 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,7,11,233]}])

theorem pr287251 : Nat.Prime 287251 := by
  primality (cert := .witnesses [.lucas {root := 12, primeFactors := [2,3,5,383]}])

theorem pr287681 : Nat.Prime 287681 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,29,31]}])

theorem pr288413 : Nat.Prime 288413 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,72103]},
    .lucas {root := 6, primeFactors := [2,3,61,197]}])

theorem pr288979 : Nat.Prime 288979 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,48163]},
    .lucas {root := 3, primeFactors := [2,3,23,349]}])

theorem pr289439 : Nat.Prime 289439 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,144719]},
    .lucas {root := 11, primeFactors := [2,7,10337]},
    .lucas {root := 3, primeFactors := [2,17,19]}])

theorem pr290047 : Nat.Prime 290047 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,48341]},
    .lucas {root := 3, primeFactors := [2,5,2417]},
    .lucas {root := 3, primeFactors := [2,151]}])

theorem pr290359 : Nat.Prime 290359 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,19,283]}])

theorem pr290393 : Nat.Prime 290393 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,36299]},
    .lucas {root := 2, primeFactors := [2,18149]},
    .lucas {root := 2, primeFactors := [2,13,349]}])

theorem pr292181 : Nat.Prime 292181 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,7,2087]},
    .lucas {root := 5, primeFactors := [2,7,149]}])

theorem pr293831 : Nat.Prime 293831 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,5,29383]},
    .lucas {root := 6, primeFactors := [2,3,59,83]}])

theorem pr293999 : Nat.Prime 293999 := by
  primality (cert := .witnesses [.lucas {root := 23, primeFactors := [2,17,8647]},
    .lucas {root := 3, primeFactors := [2,3,11,131]}])

theorem pr294169 : Nat.Prime 294169 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,7,17,103]}])

theorem pr294181 : Nat.Prime 294181 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,4903]},
    .lucas {root := 3, primeFactors := [2,3,19,43]}])

theorem pr294647 : Nat.Prime 294647 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,11,59,227]}])

theorem pr295073 : Nat.Prime 295073 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,9221]},
    .lucas {root := 2, primeFactors := [2,5,461]}])

theorem pr295333 : Nat.Prime 295333 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,24611]},
    .lucas {root := 13, primeFactors := [2,5,23,107]}])

theorem pr296027 : Nat.Prime 296027 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,148013]},
    .lucas {root := 2, primeFactors := [2,37003]},
    .lucas {root := 2, primeFactors := [2,3,7,881]}])

theorem pr296489 : Nat.Prime 296489 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,37061]},
    .lucas {root := 2, primeFactors := [2,5,17,109]}])

theorem pr297133 : Nat.Prime 297133 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,11,2251]},
    .lucas {root := 7, primeFactors := [2,3,5]}])

theorem pr297509 : Nat.Prime 297509 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,74377]},
    .lucas {root := 5, primeFactors := [2,3,1033]},
    .lucas {root := 5, primeFactors := [2,3,43]}])

theorem pr298153 : Nat.Prime 298153 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,41,101]}])

theorem pr298681 : Nat.Prime 298681 := by
  primality (cert := .witnesses [.lucas {root := 28, primeFactors := [2,3,5,19,131]}])

theorem pr299401 : Nat.Prime 299401 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,3,5,499]}])

theorem pr302191 : Nat.Prime 302191 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,7,1439]},
    .lucas {root := 7, primeFactors := [2,719]}])

theorem pr304937 : Nat.Prime 304937 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,47,811]}])

theorem pr305597 : Nat.Prime 305597 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,19,4021]},
    .lucas {root := 2, primeFactors := [2,3,5,67]}])

theorem pr306049 : Nat.Prime 306049 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,797]}])

theorem pr306533 : Nat.Prime 306533 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,197,389]}])

theorem pr307067 : Nat.Prime 307067 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,153533]},
    .lucas {root := 2, primeFactors := [2,131,293]}])

theorem pr307631 : Nat.Prime 307631 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,5,30763]},
    .lucas {root := 2, primeFactors := [2,3,1709]},
    .lucas {root := 3, primeFactors := [2,7,61]}])

theorem pr308137 : Nat.Prime 308137 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,37,347]}])

theorem pr309461 : Nat.Prime 309461 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,15473]},
    .lucas {root := 3, primeFactors := [2,967]}])

theorem pr309629 : Nat.Prime 309629 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,31,227]}])

theorem pr309779 : Nat.Prime 309779 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,29,109]}])

theorem pr310111 : Nat.Prime 310111 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,10337]},
    .lucas {root := 3, primeFactors := [2,17,19]}])

theorem pr310127 : Nat.Prime 310127 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,29,5347]},
    .lucas {root := 3, primeFactors := [2,3,11]}])

theorem pr311687 : Nat.Prime 311687 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,101,1543]},
    .lucas {root := 5, primeFactors := [2,3,257]}])

theorem pr313517 : Nat.Prime 313517 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,11197]},
    .lucas {root := 2, primeFactors := [2,3,311]}])

theorem pr313981 : Nat.Prime 313981 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,5233]},
    .lucas {root := 10, primeFactors := [2,3,109]}])

theorem pr314983 : Nat.Prime 314983 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,19,307]}])

theorem pr316991 : Nat.Prime 316991 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,5,31699]},
    .lucas {root := 2, primeFactors := [2,3,587]}])

theorem pr318443 : Nat.Prime 318443 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,89,1789]},
    .lucas {root := 6, primeFactors := [2,3,149]}])

theorem pr320063 : Nat.Prime 320063 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,160031]},
    .lucas {root := 11, primeFactors := [2,5,13,1231]},
    .lucas {root := 3, primeFactors := [2,3,5,41]}])

theorem pr320693 : Nat.Prime 320693 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,80173]},
    .lucas {root := 6, primeFactors := [2,3,17,131]}])

theorem pr321331 : Nat.Prime 321331 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,10711]},
    .lucas {root := 3, primeFactors := [2,3,5,7,17]}])

theorem pr323027 : Nat.Prime 323027 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,14683]},
    .lucas {root := 3, primeFactors := [2,3,2447]},
    .lucas {root := 5, primeFactors := [2,1223]},
    .lucas {root := 5, primeFactors := [2,13,47]}])

theorem pr324517 : Nat.Prime 324517 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,27043]},
    .lucas {root := 2, primeFactors := [2,3,4507]},
    .lucas {root := 2, primeFactors := [2,3,751]}])

theorem pr325163 : Nat.Prime 325163 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,367,443]}])

theorem pr326143 : Nat.Prime 326143 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,18119]},
    .lucas {root := 17, primeFactors := [2,9059]},
    .lucas {root := 2, primeFactors := [2,7,647]}])

theorem pr326251 : Nat.Prime 326251 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,29]}])

theorem pr326309 : Nat.Prime 326309 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,29,97]}])

theorem pr326633 : Nat.Prime 326633 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,40829]},
    .lucas {root := 2, primeFactors := [2,59,173]}])

theorem pr326659 : Nat.Prime 326659 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,54443]},
    .lucas {root := 2, primeFactors := [2,163,167]}])

theorem pr326999 : Nat.Prime 326999 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,7,23357]},
    .lucas {root := 2, primeFactors := [2,5839]},
    .lucas {root := 6, primeFactors := [2,3,7,139]}])

theorem pr327667 : Nat.Prime 327667 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,97,563]}])

theorem pr327757 : Nat.Prime 327757 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,11,13,191]}])

theorem pr328373 : Nat.Prime 328373 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,17,439]}])

theorem pr329471 : Nat.Prime 329471 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,5,47,701]}])

theorem pr329761 : Nat.Prime 329761 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,229]}])

theorem pr330203 : Nat.Prime 330203 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,107,1543]},
    .lucas {root := 5, primeFactors := [2,3,257]}])

theorem pr330689 : Nat.Prime 330689 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5167]},
    .lucas {root := 6, primeFactors := [2,3,7,41]}])

theorem pr330907 : Nat.Prime 330907 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,131,421]}])

theorem pr332273 : Nat.Prime 332273 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,19,1093]},
    .lucas {root := 5, primeFactors := [2,3,7,13]}])

theorem pr332687 : Nat.Prime 332687 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,397,419]}])

theorem pr333787 : Nat.Prime 333787 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,55631]},
    .lucas {root := 7, primeFactors := [2,5,5563]},
    .lucas {root := 2, primeFactors := [2,3,103]}])

theorem pr333793 : Nat.Prime 333793 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,19,61]}])

theorem pr335009 : Nat.Prime 335009 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,19,29]}])

theorem pr335383 : Nat.Prime 335383 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,55897]},
    .lucas {root := 5, primeFactors := [2,3,17,137]}])

theorem pr336989 : Nat.Prime 336989 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,84247]},
    .lucas {root := 5, primeFactors := [2,3,19,739]}])

theorem pr337853 : Nat.Prime 337853 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,84463]},
    .lucas {root := 5, primeFactors := [2,3,7,2011]},
    .lucas {root := 3, primeFactors := [2,3,5,67]}])

theorem pr339539 : Nat.Prime 339539 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,169769]},
    .lucas {root := 3, primeFactors := [2,21221]},
    .lucas {root := 2, primeFactors := [2,5,1061]},
    .lucas {root := 2, primeFactors := [2,5,53]}])

theorem pr340337 : Nat.Prime 340337 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,89,239]}])

theorem pr340381 : Nat.Prime 340381 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,31,61]}])

theorem pr340447 : Nat.Prime 340447 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,23,2467]},
    .lucas {root := 2, primeFactors := [2,3,137]}])

theorem pr340477 : Nat.Prime 340477 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,17,1669]},
    .lucas {root := 2, primeFactors := [2,3,139]}])

theorem pr341057 : Nat.Prime 341057 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,73]}])

theorem pr343489 : Nat.Prime 343489 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,1789]},
    .lucas {root := 6, primeFactors := [2,3,149]}])

theorem pr343823 : Nat.Prime 343823 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,353,487]}])

theorem pr343901 : Nat.Prime 343901 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,19,181]}])

theorem pr344327 : Nat.Prime 344327 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,107,1609]},
    .lucas {root := 7, primeFactors := [2,3,67]}])

theorem pr344843 : Nat.Prime 344843 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,172421]},
    .lucas {root := 2, primeFactors := [2,5,37,233]}])

theorem pr346453 : Nat.Prime 346453 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,28871]},
    .lucas {root := 13, primeFactors := [2,5,2887]},
    .lucas {root := 5, primeFactors := [2,3,13,37]}])

theorem pr347057 : Nat.Prime 347057 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,109,199]}])

theorem pr347233 : Nat.Prime 347233 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,3617]},
    .lucas {root := 3, primeFactors := [2,113]}])

theorem pr348001 : Nat.Prime 348001 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,29]}])

theorem pr348911 : Nat.Prime 348911 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,5,23,37,41]}])

theorem pr349357 : Nat.Prime 349357 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,4159]},
    .lucas {root := 3, primeFactors := [2,3,7,11]}])

theorem pr350179 : Nat.Prime 350179 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,58363]},
    .lucas {root := 2, primeFactors := [2,3,71,137]}])

theorem pr350257 : Nat.Prime 350257 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,7297]},
    .lucas {root := 5, primeFactors := [2,3,19]}])

theorem pr352043 : Nat.Prime 352043 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,176021]},
    .lucas {root := 2, primeFactors := [2,5,13,677]}])

theorem pr352543 : Nat.Prime 352543 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,58757]},
    .lucas {root := 2, primeFactors := [2,37,397]}])

theorem pr354667 : Nat.Prime 354667 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,13,4547]},
    .lucas {root := 2, primeFactors := [2,2273]},
    .lucas {root := 3, primeFactors := [2,71]}])

theorem pr358427 : Nat.Prime 358427 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,179213]},
    .lucas {root := 2, primeFactors := [2,11,4073]},
    .lucas {root := 3, primeFactors := [2,509]}])

theorem pr358541 : Nat.Prime 358541 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,7,13,197]}])

theorem pr358597 : Nat.Prime 358597 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,7,1423]},
    .lucas {root := 3, primeFactors := [2,3,79]}])

theorem pr359231 : Nat.Prime 359231 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,5,35923]},
    .lucas {root := 2, primeFactors := [2,3,5987]},
    .lucas {root := 2, primeFactors := [2,41,73]}])

theorem pr360187 : Nat.Prime 360187 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,173,347]}])

theorem pr360541 : Nat.Prime 360541 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,3,5,2003]},
    .lucas {root := 5, primeFactors := [2,7,11,13]}])

theorem pr360593 : Nat.Prime 360593 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,31,727]}])

theorem pr360977 : Nat.Prime 360977 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,11,293]}])

theorem pr361327 : Nat.Prime 361327 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,1229]},
    .lucas {root := 2, primeFactors := [2,307]}])

theorem pr361463 : Nat.Prime 361463 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,180731]},
    .lucas {root := 2, primeFactors := [2,5,11,31,53]}])

theorem pr361651 : Nat.Prime 361651 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,2411]},
    .lucas {root := 6, primeFactors := [2,5,241]}])

theorem pr362629 : Nat.Prime 362629 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,1439]},
    .lucas {root := 7, primeFactors := [2,719]}])

theorem pr362977 : Nat.Prime 362977 := by
  primality (cert := .witnesses [.lucas {root := 15, primeFactors := [2,3,19,199]}])

theorem pr365357 : Nat.Prime 365357 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,241,379]}])

theorem pr365627 : Nat.Prime 365627 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,182813]},
    .lucas {root := 2, primeFactors := [2,7,6529]},
    .lucas {root := 7, primeFactors := [2,3,17]}])

theorem pr367501 : Nat.Prime 367501 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,7]}])

theorem pr368453 : Nat.Prime 368453 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,13159]},
    .lucas {root := 3, primeFactors := [2,3,17,43]}])

theorem pr369469 : Nat.Prime 369469 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,11,311]}])

theorem pr369827 : Nat.Prime 369827 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,184913]},
    .lucas {root := 3, primeFactors := [2,7,13,127]}])

theorem pr370619 : Nat.Prime 370619 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,185309]},
    .lucas {root := 2, primeFactors := [2,46327]},
    .lucas {root := 3, primeFactors := [2,3,7,1103]},
    .lucas {root := 5, primeFactors := [2,19,29]}])

theorem pr372607 : Nat.Prime 372607 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,13,17,281]}])

theorem pr372877 : Nat.Prime 372877 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,7,23,193]}])

theorem pr374681 : Nat.Prime 374681 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,17,19,29]}])

theorem pr375103 : Nat.Prime 375103 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,7,13,229]}])

theorem pr375227 : Nat.Prime 375227 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,163,1151]},
    .lucas {root := 17, primeFactors := [2,5,23]}])

theorem pr376297 : Nat.Prime 376297 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,15679]},
    .lucas {root := 11, primeFactors := [2,3,13,67]}])

theorem pr376949 : Nat.Prime 376949 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,13,659]}])

theorem pr377183 : Nat.Prime 377183 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,13,89,163]}])

theorem pr378353 : Nat.Prime 378353 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,13,17,107]}])

theorem pr379081 : Nat.Prime 379081 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,13]}])

theorem pr380311 : Nat.Prime 380311 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,7,1811]},
    .lucas {root := 6, primeFactors := [2,5,181]}])

theorem pr380533 : Nat.Prime 380533 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,19,1669]},
    .lucas {root := 2, primeFactors := [2,3,139]}])

theorem pr381523 : Nat.Prime 381523 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,63587]},
    .lucas {root := 2, primeFactors := [2,31793]},
    .lucas {root := 3, primeFactors := [2,1987]},
    .lucas {root := 2, primeFactors := [2,3,331]}])

theorem pr381761 : Nat.Prime 381761 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,1193]},
    .lucas {root := 3, primeFactors := [2,149]}])

theorem pr381911 : Nat.Prime 381911 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,5,181,211]}])

theorem pr382553 : Nat.Prime 382553 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,47819]},
    .lucas {root := 2, primeFactors := [2,23909]},
    .lucas {root := 2, primeFactors := [2,43,139]}])

theorem pr383099 : Nat.Prime 383099 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,31,37,167]}])

theorem pr383171 : Nat.Prime 383171 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,38317]},
    .lucas {root := 2, primeFactors := [2,3,31,103]}])

theorem pr385397 : Nat.Prime 385397 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,19,461]}])

theorem pr385661 : Nat.Prime 385661 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,11,1753]},
    .lucas {root := 7, primeFactors := [2,3,73]}])

theorem pr385831 : Nat.Prime 385831 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,1429]},
    .lucas {root := 6, primeFactors := [2,3,7,17]}])

theorem pr385991 : Nat.Prime 385991 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,5,11,29]}])

theorem pr385997 : Nat.Prime 385997 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13,571]}])

theorem pr386051 : Nat.Prime 386051 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,7,1103]},
    .lucas {root := 5, primeFactors := [2,19,29]}])

theorem pr387227 : Nat.Prime 387227 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,17,1627]},
    .lucas {root := 3, primeFactors := [2,3,271]}])

theorem pr387433 : Nat.Prime 387433 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,5381]},
    .lucas {root := 3, primeFactors := [2,5,269]}])

theorem pr387853 : Nat.Prime 387853 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,32321]},
    .lucas {root := 6, primeFactors := [2,5,101]}])

theorem pr388373 : Nat.Prime 388373 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,151,643]}])

theorem pr390161 : Nat.Prime 390161 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,4877]},
    .lucas {root := 2, primeFactors := [2,23,53]}])

theorem pr392473 : Nat.Prime 392473 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,23,79]}])

theorem pr392663 : Nat.Prime 392663 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,196331]},
    .lucas {root := 2, primeFactors := [2,5,29,677]}])

theorem pr392923 : Nat.Prime 392923 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,83,263]}])

theorem pr393143 : Nat.Prime 393143 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,17,31,373]}])

theorem pr394201 : Nat.Prime 394201 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,73]}])

theorem pr394993 : Nat.Prime 394993 := by
  primality (cert := .witnesses [.lucas {root := 19, primeFactors := [2,3,13,211]}])

theorem pr397489 : Nat.Prime 397489 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,3,7,13]}])

theorem pr397751 : Nat.Prime 397751 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,5,37,43]}])

theorem pr398693 : Nat.Prime 398693 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,29,491]}])

theorem pr398759 : Nat.Prime 398759 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,199379]},
    .lucas {root := 2, primeFactors := [2,99689]},
    .lucas {root := 3, primeFactors := [2,17,733]}])

theorem pr399059 : Nat.Prime 399059 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,17,97]}])

theorem pr399389 : Nat.Prime 399389 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,29,313]}])

theorem pr399557 : Nat.Prime 399557 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,23,43,101]}])

theorem pr399871 : Nat.Prime 399871 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,1481]},
    .lucas {root := 3, primeFactors := [2,5,37]}])

theorem pr400409 : Nat.Prime 400409 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,50051]},
    .lucas {root := 2, primeFactors := [2,5,7,11,13]}])

theorem pr402023 : Nat.Prime 402023 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,201011]},
    .lucas {root := 2, primeFactors := [2,5,20101]},
    .lucas {root := 6, primeFactors := [2,3,5,67]}])

theorem pr402859 : Nat.Prime 402859 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,22381]},
    .lucas {root := 10, primeFactors := [2,3,5,373]}])

theorem pr403717 : Nat.Prime 403717 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,17,1979]},
    .lucas {root := 2, primeFactors := [2,23,43]}])

theorem pr403721 : Nat.Prime 403721 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,10093]},
    .lucas {root := 2, primeFactors := [2,3,29]}])

theorem pr404713 : Nat.Prime 404713 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,7,11,73]}])

theorem pr405373 : Nat.Prime 405373 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,11,37,83]}])

theorem pr405499 : Nat.Prime 405499 := by
  primality (cert := .witnesses [.lucas {root := 14, primeFactors := [2,3,19,3557]},
    .lucas {root := 2, primeFactors := [2,7,127]}])

theorem pr406183 : Nat.Prime 406183 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,19,509]}])

theorem pr406907 : Nat.Prime 406907 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,31,6563]},
    .lucas {root := 5, primeFactors := [2,17,193]}])

theorem pr407119 : Nat.Prime 407119 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,67853]},
    .lucas {root := 2, primeFactors := [2,16963]},
    .lucas {root := 2, primeFactors := [2,3,11,257]}])

theorem pr409261 : Nat.Prime 409261 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,19,359]}])

theorem pr409961 : Nat.Prime 409961 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,37,277]}])

theorem pr410239 : Nat.Prime 410239 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,71,107]}])

theorem pr411101 : Nat.Prime 411101 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,4111]},
    .lucas {root := 12, primeFactors := [2,3,5,137]}])

theorem pr412457 : Nat.Prime 412457 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,11,43,109]}])

theorem pr412591 : Nat.Prime 412591 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,17,809]}])

theorem pr414157 : Nat.Prime 414157 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,34513]},
    .lucas {root := 11, primeFactors := [2,3,719]}])

theorem pr417037 : Nat.Prime 417037 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,23,1511]},
    .lucas {root := 11, primeFactors := [2,5,151]}])

theorem pr418069 : Nat.Prime 418069 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,79]}])

theorem pr418799 : Nat.Prime 418799 := by
  primality (cert := .witnesses [.lucas {root := 19, primeFactors := [2,19,103,107]}])

theorem pr419183 : Nat.Prime 419183 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,31,6761]},
    .lucas {root := 3, primeFactors := [2,5,13]}])

theorem pr419579 : Nat.Prime 419579 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,209789]},
    .lucas {root := 2, primeFactors := [2,179,293]}])

theorem pr419597 : Nat.Prime 419597 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,19,5521]},
    .lucas {root := 11, primeFactors := [2,3,5,23]}])

theorem pr420349 : Nat.Prime 420349 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,23,1523]},
    .lucas {root := 2, primeFactors := [2,761]}])

theorem pr420503 : Nat.Prime 420503 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,53,3967]},
    .lucas {root := 6, primeFactors := [2,3,661]}])

theorem pr421381 : Nat.Prime 421381 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,2341]},
    .lucas {root := 7, primeFactors := [2,3,5,13]}])

theorem pr421891 : Nat.Prime 421891 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,7,41]}])

theorem pr422459 : Nat.Prime 422459 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,211229]},
    .lucas {root := 2, primeFactors := [2,52807]},
    .lucas {root := 5, primeFactors := [2,3,13,677]}])

theorem pr427711 : Nat.Prime 427711 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,53,269]}])

theorem pr428249 : Nat.Prime 428249 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,199,269]}])

theorem pr429223 : Nat.Prime 429223 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,71537]},
    .lucas {root := 3, primeFactors := [2,17,263]}])

theorem pr429467 : Nat.Prime 429467 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,214733]},
    .lucas {root := 2, primeFactors := [2,7,7669]},
    .lucas {root := 2, primeFactors := [2,3,71]}])

theorem pr430057 : Nat.Prime 430057 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,11,181]}])

theorem pr430259 : Nat.Prime 430259 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,43,5003]},
    .lucas {root := 2, primeFactors := [2,41,61]}])

theorem pr430513 : Nat.Prime 430513 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,8969]},
    .lucas {root := 3, primeFactors := [2,19,59]}])

theorem pr430783 : Nat.Prime 430783 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,11,61,107]}])

theorem pr430883 : Nat.Prime 430883 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,17,19,23,29]}])

theorem pr430999 : Nat.Prime 430999 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,29,2477]},
    .lucas {root := 2, primeFactors := [2,619]}])

theorem pr431017 : Nat.Prime 431017 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,17959]},
    .lucas {root := 6, primeFactors := [2,3,41,73]}])

theorem pr432983 : Nat.Prime 432983 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,11,19681]},
    .lucas {root := 11, primeFactors := [2,3,5,41]}])

theorem pr433117 : Nat.Prime 433117 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,53,227]}])

theorem pr435641 : Nat.Prime 435641 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,10891]},
    .lucas {root := 2, primeFactors := [2,3,5,11]}])

theorem pr436463 : Nat.Prime 436463 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,13,16787]},
    .lucas {root := 2, primeFactors := [2,7,11,109]}])

theorem pr436999 : Nat.Prime 436999 := by
  primality (cert := .witnesses [.lucas {root := 15, primeFactors := [2,3,173,421]}])

theorem pr437219 : Nat.Prime 437219 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,71,3079]},
    .lucas {root := 6, primeFactors := [2,3,19]}])

theorem pr441307 : Nat.Prime 441307 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,24517]},
    .lucas {root := 5, primeFactors := [2,3,227]}])

theorem pr443129 : Nat.Prime 443129 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,7,41,193]}])

theorem pr443189 : Nat.Prime 443189 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,101,1097]},
    .lucas {root := 3, primeFactors := [2,137]}])

theorem pr443867 : Nat.Prime 443867 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,41,5413]},
    .lucas {root := 5, primeFactors := [2,3,11,41]}])

theorem pr445169 : Nat.Prime 445169 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,27823]},
    .lucas {root := 6, primeFactors := [2,3,4637]},
    .lucas {root := 2, primeFactors := [2,19,61]}])

theorem pr446221 : Nat.Prime 446221 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,37,67]}])

theorem pr446549 : Nat.Prime 446549 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,111637]},
    .lucas {root := 5, primeFactors := [2,3,7,443]}])

theorem pr446597 : Nat.Prime 446597 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,311,359]}])

theorem pr449201 : Nat.Prime 449201 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,1123]},
    .lucas {root := 2, primeFactors := [2,3,11,17]}])

theorem pr450797 : Nat.Prime 450797 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,251,449]}])

theorem pr453571 : Nat.Prime 453571 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,13,1163]},
    .lucas {root := 5, primeFactors := [2,7,83]}])

theorem pr454723 : Nat.Prime 454723 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,75787]},
    .lucas {root := 5, primeFactors := [2,3,17,743]}])

theorem pr455053 : Nat.Prime 455053 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,13,2917]},
    .lucas {root := 5, primeFactors := [2,3]}])

theorem pr456503 : Nat.Prime 456503 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,228251]},
    .lucas {root := 2, primeFactors := [2,5,11,83]}])

theorem pr457213 : Nat.Prime 457213 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,7,5443]},
    .lucas {root := 2, primeFactors := [2,3,907]}])

theorem pr459509 : Nat.Prime 459509 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,16411]},
    .lucas {root := 3, primeFactors := [2,3,5,547]}])

theorem pr460301 : Nat.Prime 460301 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,4603]},
    .lucas {root := 2, primeFactors := [2,3,13,59]}])

theorem pr462199 : Nat.Prime 462199 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,11,47,149]}])

theorem pr462373 : Nat.Prime 462373 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,53,727]}])

theorem pr462827 : Nat.Prime 462827 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,13,2543]},
    .lucas {root := 5, primeFactors := [2,31,41]}])

theorem pr464173 : Nat.Prime 464173 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,47,823]}])

theorem pr464447 : Nat.Prime 464447 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,181,1283]},
    .lucas {root := 2, primeFactors := [2,641]}])

theorem pr464927 : Nat.Prime 464927 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,7,11,3019]},
    .lucas {root := 2, primeFactors := [2,3,503]}])

theorem pr465317 : Nat.Prime 465317 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,116329]},
    .lucas {root := 13, primeFactors := [2,3,37,131]}])

theorem pr466331 : Nat.Prime 466331 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,46633]},
    .lucas {root := 5, primeFactors := [2,3,29,67]}])

theorem pr467009 : Nat.Prime 467009 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7297]},
    .lucas {root := 5, primeFactors := [2,3,19]}])

theorem pr467329 : Nat.Prime 467329 := by
  primality (cert := .witnesses [.lucas {root := 23, primeFactors := [2,3,1217]},
    .lucas {root := 3, primeFactors := [2,19]}])

theorem pr468319 : Nat.Prime 468319 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,89,877]}])

theorem pr468619 : Nat.Prime 468619 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,83,941]}])

theorem pr469673 : Nat.Prime 469673 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,8387]},
    .lucas {root := 2, primeFactors := [2,7,599]}])

theorem pr469753 : Nat.Prime 469753 := by
  primality (cert := .witnesses [.lucas {root := 15, primeFactors := [2,3,23,37]}])

theorem pr470021 : Nat.Prime 470021 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,71,331]}])

theorem pr470227 : Nat.Prime 470227 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,109,719]}])

theorem pr470627 : Nat.Prime 470627 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13,23,787]}])

end DC1429
