import Mathlib
namespace DC1429

theorem pr4363 : Nat.Prime 4363 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,727]}])

theorem pr4373 : Nat.Prime 4373 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,1093]},
    .lucas {root := 5, primeFactors := [2,3,7,13]}])

theorem pr4391 : Nat.Prime 4391 := by
  primality (cert := .witnesses [.lucas {root := 14, primeFactors := [2,5,439]}])

theorem pr4397 : Nat.Prime 4397 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,157]}])

theorem pr4421 : Nat.Prime 4421 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,13,17]}])

theorem pr4423 : Nat.Prime 4423 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,11,67]}])

theorem pr4441 : Nat.Prime 4441 := by
  primality (cert := .witnesses [.lucas {root := 21, primeFactors := [2,3,5,37]}])

theorem pr4447 : Nat.Prime 4447 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,13,19]}])

theorem pr4451 : Nat.Prime 4451 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,89]}])

theorem pr4457 : Nat.Prime 4457 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,557]}])

theorem pr4463 : Nat.Prime 4463 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,23,97]}])

theorem pr4481 : Nat.Prime 4481 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,7]}])

theorem pr4483 : Nat.Prime 4483 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,83]}])

theorem pr4561 : Nat.Prime 4561 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,5,19]}])

theorem pr4637 : Nat.Prime 4637 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,19,61]}])

theorem pr4703 : Nat.Prime 4703 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,2351]},
    .lucas {root := 13, primeFactors := [2,5,47]}])

theorem pr4751 : Nat.Prime 4751 := by
  primality (cert := .witnesses [.lucas {root := 19, primeFactors := [2,5,19]}])

theorem pr4793 : Nat.Prime 4793 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,599]}])

theorem pr4877 : Nat.Prime 4877 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,23,53]}])

theorem pr4919 : Nat.Prime 4919 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,2459]},
    .lucas {root := 2, primeFactors := [2,1229]},
    .lucas {root := 2, primeFactors := [2,307]}])

theorem pr4937 : Nat.Prime 4937 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,617]}])

theorem pr4967 : Nat.Prime 4967 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,13,191]}])

theorem pr4973 : Nat.Prime 4973 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,113]}])

theorem pr4987 : Nat.Prime 4987 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,277]}])

theorem pr5003 : Nat.Prime 5003 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,41,61]}])

theorem pr5051 : Nat.Prime 5051 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,101]}])

theorem pr5059 : Nat.Prime 5059 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,281]}])

theorem pr5099 : Nat.Prime 5099 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,2549]},
    .lucas {root := 2, primeFactors := [2,7,13]}])

theorem pr5179 : Nat.Prime 5179 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,863]}])

theorem pr5237 : Nat.Prime 5237 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,11,17]}])

theorem pr5273 : Nat.Prime 5273 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,659]}])

theorem pr5333 : Nat.Prime 5333 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,31,43]}])

theorem pr5381 : Nat.Prime 5381 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,269]}])

theorem pr5393 : Nat.Prime 5393 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,337]}])

theorem pr5413 : Nat.Prime 5413 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,11,41]}])

theorem pr5479 : Nat.Prime 5479 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,11,83]}])

theorem pr5501 : Nat.Prime 5501 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,11]}])

theorem pr5503 : Nat.Prime 5503 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,131]}])

theorem pr5521 : Nat.Prime 5521 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,5,23]}])

theorem pr5531 : Nat.Prime 5531 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,5,7,79]}])

theorem pr5569 : Nat.Prime 5569 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,29]}])

theorem pr5693 : Nat.Prime 5693 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,1423]},
    .lucas {root := 3, primeFactors := [2,3,79]}])

theorem pr5821 : Nat.Prime 5821 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,97]}])

theorem pr5953 : Nat.Prime 5953 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,31]}])

theorem pr6029 : Nat.Prime 6029 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,137]}])

theorem pr6037 : Nat.Prime 6037 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,503]}])

theorem pr6121 : Nat.Prime 6121 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,17]}])

theorem pr6199 : Nat.Prime 6199 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,1033]},
    .lucas {root := 5, primeFactors := [2,3,43]}])

theorem pr6203 : Nat.Prime 6203 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,443]}])

theorem pr6211 : Nat.Prime 6211 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,23]}])

theorem pr6269 : Nat.Prime 6269 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,1567]},
    .lucas {root := 3, primeFactors := [2,3,29]}])

theorem pr6277 : Nat.Prime 6277 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,523]}])

theorem pr6299 : Nat.Prime 6299 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,47,67]}])

theorem pr6311 : Nat.Prime 6311 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,5,631]}])

theorem pr6353 : Nat.Prime 6353 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,397]}])

theorem pr6367 : Nat.Prime 6367 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,1061]},
    .lucas {root := 2, primeFactors := [2,5,53]}])

theorem pr6481 : Nat.Prime 6481 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5]}])

theorem pr6551 : Nat.Prime 6551 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,5,131]}])

theorem pr6563 : Nat.Prime 6563 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,17,193]}])

theorem pr6581 : Nat.Prime 6581 := by
  primality (cert := .witnesses [.lucas {root := 14, primeFactors := [2,5,7,47]}])

theorem pr6607 : Nat.Prime 6607 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,367]}])

theorem pr6653 : Nat.Prime 6653 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,1663]},
    .lucas {root := 3, primeFactors := [2,3,277]}])

theorem pr6673 : Nat.Prime 6673 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,139]}])

theorem pr6691 : Nat.Prime 6691 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,223]}])

theorem pr6833 : Nat.Prime 6833 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,61]}])

theorem pr6863 : Nat.Prime 6863 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,47,73]}])

theorem pr6947 : Nat.Prime 6947 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,23,151]}])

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

theorem pr7129 : Nat.Prime 7129 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,11]}])

theorem pr7207 : Nat.Prime 7207 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,1201]},
    .lucas {root := 11, primeFactors := [2,3,5]}])

theorem pr7247 : Nat.Prime 7247 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3623]},
    .lucas {root := 5, primeFactors := [2,1811]},
    .lucas {root := 6, primeFactors := [2,5,181]}])

theorem pr7369 : Nat.Prime 7369 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,307]}])

theorem pr7433 : Nat.Prime 7433 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,929]}])

theorem pr7481 : Nat.Prime 7481 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,11,17]}])

theorem pr7559 : Nat.Prime 7559 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3779]},
    .lucas {root := 2, primeFactors := [2,1889]},
    .lucas {root := 3, primeFactors := [2,59]}])

theorem pr7561 : Nat.Prime 7561 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,5,7]}])

theorem pr7589 : Nat.Prime 7589 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,271]}])

theorem pr7669 : Nat.Prime 7669 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,71]}])

theorem pr7673 : Nat.Prime 7673 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,137]}])

theorem pr7757 : Nat.Prime 7757 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,277]}])

theorem pr7853 : Nat.Prime 7853 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13,151]}])

theorem pr7867 : Nat.Prime 7867 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,19,23]}])

theorem pr7901 : Nat.Prime 7901 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,79]}])

theorem pr7937 : Nat.Prime 7937 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,31]}])

theorem pr7993 : Nat.Prime 7993 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,37]}])

theorem pr8053 : Nat.Prime 8053 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,11,61]}])

theorem pr8089 : Nat.Prime 8089 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,3,337]}])

theorem pr8147 : Nat.Prime 8147 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,4073]},
    .lucas {root := 3, primeFactors := [2,509]}])

theorem pr8161 : Nat.Prime 8161 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,17]}])

theorem pr8171 : Nat.Prime 8171 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,19,43]}])

theorem pr8243 : Nat.Prime 8243 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13,317]}])

theorem pr8269 : Nat.Prime 8269 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,13,53]}])

theorem pr8273 : Nat.Prime 8273 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,11,47]}])

theorem pr8429 : Nat.Prime 8429 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,43]}])

theorem pr8431 : Nat.Prime 8431 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,281]}])

theorem pr8513 : Nat.Prime 8513 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,7,19]}])

theorem pr8539 : Nat.Prime 8539 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,1423]},
    .lucas {root := 3, primeFactors := [2,3,79]}])

theorem pr8627 : Nat.Prime 8627 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,19,227]}])

theorem pr8941 : Nat.Prime 8941 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,149]}])

theorem pr9011 : Nat.Prime 9011 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,17,53]}])

theorem pr9041 : Nat.Prime 9041 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,113]}])

theorem pr9059 : Nat.Prime 9059 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,647]}])

theorem pr9137 : Nat.Prime 9137 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,571]}])

theorem pr9173 : Nat.Prime 9173 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,2293]},
    .lucas {root := 2, primeFactors := [2,3,191]}])

theorem pr9181 : Nat.Prime 9181 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,17]}])

theorem pr9241 : Nat.Prime 9241 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,5,7,11]}])

theorem pr9391 : Nat.Prime 9391 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,313]}])

theorem pr9433 : Nat.Prime 9433 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,131]}])

theorem pr9539 : Nat.Prime 9539 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,19,251]}])

theorem pr9623 : Nat.Prime 9623 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,17,283]}])

theorem pr9689 : Nat.Prime 9689 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,173]}])

theorem pr9721 : Nat.Prime 9721 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5]}])

theorem pr9733 : Nat.Prime 9733 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,811]}])

theorem pr9829 : Nat.Prime 9829 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,7,13]}])

theorem pr9931 : Nat.Prime 9931 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,5,331]}])

theorem pr10007 : Nat.Prime 10007 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,5003]},
    .lucas {root := 2, primeFactors := [2,41,61]}])

theorem pr10243 : Nat.Prime 10243 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,569]}])

theorem pr10273 : Nat.Prime 10273 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,107]}])

theorem pr10303 : Nat.Prime 10303 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,17,101]}])

theorem pr10313 : Nat.Prime 10313 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,1289]},
    .lucas {root := 6, primeFactors := [2,7,23]}])

theorem pr10321 : Nat.Prime 10321 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,43]}])

theorem pr10453 : Nat.Prime 10453 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,13,67]}])

theorem pr10567 : Nat.Prime 10567 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,587]}])

theorem pr10607 : Nat.Prime 10607 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,5303]},
    .lucas {root := 5, primeFactors := [2,11,241]}])

theorem pr10627 : Nat.Prime 10627 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,7,11,23]}])

theorem pr10781 : Nat.Prime 10781 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,5,7,11]}])

theorem pr10789 : Nat.Prime 10789 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,29,31]}])

theorem pr10859 : Nat.Prime 10859 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,61,89]}])

theorem pr10889 : Nat.Prime 10889 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,1361]},
    .lucas {root := 3, primeFactors := [2,5,17]}])

theorem pr10903 : Nat.Prime 10903 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,23,79]}])

theorem pr11069 : Nat.Prime 11069 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,2767]},
    .lucas {root := 3, primeFactors := [2,3,461]}])

theorem pr11093 : Nat.Prime 11093 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,47,59]}])

theorem pr11149 : Nat.Prime 11149 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,929]}])

theorem pr11213 : Nat.Prime 11213 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,2803]},
    .lucas {root := 2, primeFactors := [2,3,467]}])

theorem pr11311 : Nat.Prime 11311 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,13,29]}])

theorem pr11329 : Nat.Prime 11329 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,59]}])

theorem pr11369 : Nat.Prime 11369 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,29]}])

theorem pr11393 : Nat.Prime 11393 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,89]}])

theorem pr11489 : Nat.Prime 11489 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,359]}])

theorem pr11503 : Nat.Prime 11503 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,71]}])

theorem pr11527 : Nat.Prime 11527 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,17,113]}])

theorem pr11587 : Nat.Prime 11587 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,1931]},
    .lucas {root := 2, primeFactors := [2,5,193]}])

theorem pr11689 : Nat.Prime 11689 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,487]}])

theorem pr11717 : Nat.Prime 11717 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,29,101]}])

theorem pr11813 : Nat.Prime 11813 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,2953]},
    .lucas {root := 13, primeFactors := [2,3,41]}])

theorem pr11839 : Nat.Prime 11839 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,1973]},
    .lucas {root := 2, primeFactors := [2,17,29]}])

theorem pr11897 : Nat.Prime 11897 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,1487]},
    .lucas {root := 5, primeFactors := [2,743]}])

theorem pr11909 : Nat.Prime 11909 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13,229]}])

theorem pr12007 : Nat.Prime 12007 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,23,29]}])

theorem pr12049 : Nat.Prime 12049 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,251]}])

theorem pr12113 : Nat.Prime 12113 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,757]}])

theorem pr12211 : Nat.Prime 12211 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,11,37]}])

theorem pr12239 : Nat.Prime 12239 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,29,211]}])

theorem pr12263 : Nat.Prime 12263 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,6131]},
    .lucas {root := 2, primeFactors := [2,5,613]}])

theorem pr12379 : Nat.Prime 12379 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,2063]},
    .lucas {root := 5, primeFactors := [2,1031]},
    .lucas {root := 14, primeFactors := [2,5,103]}])

theorem pr12409 : Nat.Prime 12409 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,11,47]}])

theorem pr12451 : Nat.Prime 12451 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,83]}])

theorem pr12517 : Nat.Prime 12517 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,7,149]}])

theorem pr12539 : Nat.Prime 12539 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,6269]},
    .lucas {root := 2, primeFactors := [2,1567]},
    .lucas {root := 3, primeFactors := [2,3,29]}])

theorem pr12541 : Nat.Prime 12541 := by
  primality (cert := .witnesses [.lucas {root := 14, primeFactors := [2,3,5,11,19]}])

theorem pr12611 : Nat.Prime 12611 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,13,97]}])

theorem pr12637 : Nat.Prime 12637 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,13]}])

theorem pr12809 : Nat.Prime 12809 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,1601]},
    .lucas {root := 3, primeFactors := [2,5]}])

theorem pr12889 : Nat.Prime 12889 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,179]}])

theorem pr12907 : Nat.Prime 12907 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,239]}])

theorem pr12923 : Nat.Prime 12923 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,13,71]}])

theorem pr13001 : Nat.Prime 13001 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,13]}])

theorem pr13043 : Nat.Prime 13043 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,6521]},
    .lucas {root := 6, primeFactors := [2,5,163]}])

theorem pr13093 : Nat.Prime 13093 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,1091]},
    .lucas {root := 2, primeFactors := [2,5,109]}])

theorem pr13151 : Nat.Prime 13151 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,5,263]}])

theorem pr13217 : Nat.Prime 13217 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,59]}])

theorem pr13291 : Nat.Prime 13291 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,443]}])

theorem pr13309 : Nat.Prime 13309 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,1109]},
    .lucas {root := 2, primeFactors := [2,277]}])

theorem pr13381 : Nat.Prime 13381 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,5,223]}])

theorem pr13457 : Nat.Prime 13457 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,29]}])

theorem pr13537 : Nat.Prime 13537 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,47]}])

theorem pr13567 : Nat.Prime 13567 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,17,19]}])

theorem pr13591 : Nat.Prime 13591 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,151]}])

theorem pr13613 : Nat.Prime 13613 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,41,83]}])

theorem pr13627 : Nat.Prime 13627 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,757]}])

theorem pr13679 : Nat.Prime 13679 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,7,977]}])

theorem pr13691 : Nat.Prime 13691 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,37]}])

theorem pr13831 : Nat.Prime 13831 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,461]}])

theorem pr13859 : Nat.Prime 13859 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13,41]}])

theorem pr13879 : Nat.Prime 13879 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,257]}])

theorem pr13901 : Nat.Prime 13901 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,139]}])

theorem pr14051 : Nat.Prime 14051 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,281]}])

theorem pr14081 : Nat.Prime 14081 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,11]}])

theorem pr14221 : Nat.Prime 14221 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,79]}])

theorem pr14251 : Nat.Prime 14251 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,19]}])

theorem pr14281 : Nat.Prime 14281 := by
  primality (cert := .witnesses [.lucas {root := 19, primeFactors := [2,3,5,7,17]}])

theorem pr14347 : Nat.Prime 14347 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,797]}])

theorem pr14387 : Nat.Prime 14387 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7193]},
    .lucas {root := 3, primeFactors := [2,29,31]}])

theorem pr14549 : Nat.Prime 14549 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3637]},
    .lucas {root := 2, primeFactors := [2,3,101]}])

theorem pr14557 : Nat.Prime 14557 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,1213]},
    .lucas {root := 2, primeFactors := [2,3,101]}])

theorem pr14629 : Nat.Prime 14629 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,23,53]}])

theorem pr14767 : Nat.Prime 14767 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,23,107]}])

theorem pr14869 : Nat.Prime 14869 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,59]}])

theorem pr14879 : Nat.Prime 14879 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,43,173]}])

theorem pr14951 : Nat.Prime 14951 := by
  primality (cert := .witnesses [.lucas {root := 19, primeFactors := [2,5,13,23]}])

theorem pr15031 : Nat.Prime 15031 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,167]}])

theorem pr15061 : Nat.Prime 15061 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,251]}])

theorem pr15107 : Nat.Prime 15107 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,13,83]}])

theorem pr15131 : Nat.Prime 15131 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,17,89]}])

theorem pr15329 : Nat.Prime 15329 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,479]}])

theorem pr15349 : Nat.Prime 15349 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,1279]},
    .lucas {root := 3, primeFactors := [2,3,71]}])

theorem pr15359 : Nat.Prime 15359 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,7,1097]},
    .lucas {root := 3, primeFactors := [2,137]}])

theorem pr15361 : Nat.Prime 15361 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5]}])

theorem pr15427 : Nat.Prime 15427 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,857]}])

theorem pr15493 : Nat.Prime 15493 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,1291]},
    .lucas {root := 2, primeFactors := [2,3,5,43]}])

theorem pr15541 : Nat.Prime 15541 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,7,37]}])

theorem pr15569 : Nat.Prime 15569 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,139]}])

theorem pr15661 : Nat.Prime 15661 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,29]}])

theorem pr15667 : Nat.Prime 15667 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,373]}])

theorem pr15679 : Nat.Prime 15679 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,13,67]}])

theorem pr15749 : Nat.Prime 15749 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,31,127]}])

theorem pr15761 : Nat.Prime 15761 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,197]}])

theorem pr15877 : Nat.Prime 15877 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,7]}])

theorem pr15937 : Nat.Prime 15937 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,83]}])

theorem pr16057 : Nat.Prime 16057 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,223]}])

theorem pr16061 : Nat.Prime 16061 := by
  primality (cert := .witnesses [.lucas {root := 12, primeFactors := [2,5,11,73]}])

theorem pr16183 : Nat.Prime 16183 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,29,31]}])

theorem pr16187 : Nat.Prime 16187 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,8093]},
    .lucas {root := 2, primeFactors := [2,7,17]}])

theorem pr16333 : Nat.Prime 16333 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,1361]},
    .lucas {root := 3, primeFactors := [2,5,17]}])

theorem pr16339 : Nat.Prime 16339 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,389]}])

theorem pr16453 : Nat.Prime 16453 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,457]}])

theorem pr16477 : Nat.Prime 16477 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,1373]},
    .lucas {root := 2, primeFactors := [2,7]}])

theorem pr16487 : Nat.Prime 16487 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,8243]},
    .lucas {root := 2, primeFactors := [2,13,317]}])

theorem pr16519 : Nat.Prime 16519 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,2753]},
    .lucas {root := 3, primeFactors := [2,43]}])

theorem pr16619 : Nat.Prime 16619 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,1187]},
    .lucas {root := 2, primeFactors := [2,593]}])

theorem pr16661 : Nat.Prime 16661 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,5,7,17]}])

theorem pr16693 : Nat.Prime 16693 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,13,107]}])

theorem pr16741 : Nat.Prime 16741 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,31]}])

theorem pr16759 : Nat.Prime 16759 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,19]}])

theorem pr16763 : Nat.Prime 16763 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,17,29]}])

theorem pr16829 : Nat.Prime 16829 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,601]}])

theorem pr16987 : Nat.Prime 16987 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,19,149]}])

theorem pr17053 : Nat.Prime 17053 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,29]}])

theorem pr17257 : Nat.Prime 17257 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,719]}])

theorem pr17291 : Nat.Prime 17291 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,7,13,19]}])

theorem pr17341 : Nat.Prime 17341 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,17]}])

theorem pr17393 : Nat.Prime 17393 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,1087]},
    .lucas {root := 3, primeFactors := [2,3,181]}])

theorem pr17417 : Nat.Prime 17417 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,311]}])

theorem pr17419 : Nat.Prime 17419 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,2903]},
    .lucas {root := 5, primeFactors := [2,1451]},
    .lucas {root := 2, primeFactors := [2,5,29]}])

theorem pr17471 : Nat.Prime 17471 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,5,1747]},
    .lucas {root := 2, primeFactors := [2,3,97]}])

theorem pr17489 : Nat.Prime 17489 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,1093]},
    .lucas {root := 5, primeFactors := [2,3,7,13]}])

theorem pr17569 : Nat.Prime 17569 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,61]}])

theorem pr17597 : Nat.Prime 17597 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,53,83]}])

theorem pr17599 : Nat.Prime 17599 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,7,419]}])

theorem pr17623 : Nat.Prime 17623 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,11,89]}])

theorem pr17627 : Nat.Prime 17627 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,1259]},
    .lucas {root := 2, primeFactors := [2,17,37]}])

theorem pr17729 : Nat.Prime 17729 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,277]}])

theorem pr17761 : Nat.Prime 17761 := by
  primality (cert := .witnesses [.lucas {root := 19, primeFactors := [2,3,5,37]}])

theorem pr17837 : Nat.Prime 17837 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,13]}])

theorem pr17839 : Nat.Prime 17839 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,991]}])

theorem pr17881 : Nat.Prime 17881 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,149]}])

theorem pr17903 : Nat.Prime 17903 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,8951]},
    .lucas {root := 13, primeFactors := [2,5,179]}])

theorem pr17989 : Nat.Prime 17989 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,1499]},
    .lucas {root := 2, primeFactors := [2,7,107]}])

theorem pr18047 : Nat.Prime 18047 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,7,1289]},
    .lucas {root := 6, primeFactors := [2,7,23]}])

theorem pr18121 : Nat.Prime 18121 := by
  primality (cert := .witnesses [.lucas {root := 23, primeFactors := [2,3,5,151]}])

theorem pr18131 : Nat.Prime 18131 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,5,7,37]}])

theorem pr18143 : Nat.Prime 18143 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,47,193]}])

theorem pr18191 : Nat.Prime 18191 := by
  primality (cert := .witnesses [.lucas {root := 29, primeFactors := [2,5,17,107]}])

theorem pr18233 : Nat.Prime 18233 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,43,53]}])

theorem pr18251 : Nat.Prime 18251 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,73]}])

theorem pr18329 : Nat.Prime 18329 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,29,79]}])

theorem pr18433 : Nat.Prime 18433 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3]}])

theorem pr18541 : Nat.Prime 18541 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,103]}])

theorem pr18587 : Nat.Prime 18587 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,9293]},
    .lucas {root := 2, primeFactors := [2,23,101]}])

theorem pr18679 : Nat.Prime 18679 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,11,283]}])

theorem pr18757 : Nat.Prime 18757 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,521]}])

theorem pr18869 : Nat.Prime 18869 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,53,89]}])

theorem pr18911 : Nat.Prime 18911 := by
  primality (cert := .witnesses [.lucas {root := 14, primeFactors := [2,5,31,61]}])

theorem pr18913 : Nat.Prime 18913 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,197]}])

theorem pr18947 : Nat.Prime 18947 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,9473]},
    .lucas {root := 3, primeFactors := [2,37]}])

theorem pr19001 : Nat.Prime 19001 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,19]}])

theorem pr19081 : Nat.Prime 19081 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,3,5,53]}])

theorem pr19231 : Nat.Prime 19231 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,641]}])

theorem pr19237 : Nat.Prime 19237 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,229]}])

theorem pr19249 : Nat.Prime 19249 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,401]}])

theorem pr19267 : Nat.Prime 19267 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,13,19]}])

theorem pr19403 : Nat.Prime 19403 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,89,109]}])

theorem pr19429 : Nat.Prime 19429 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,1619]},
    .lucas {root := 2, primeFactors := [2,809]}])

theorem pr19447 : Nat.Prime 19447 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,463]}])

theorem pr19553 : Nat.Prime 19553 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,13,47]}])

theorem pr19661 : Nat.Prime 19661 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,983]}])

theorem pr19699 : Nat.Prime 19699 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,7,67]}])

theorem pr19763 : Nat.Prime 19763 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,41,241]}])

theorem pr19841 : Nat.Prime 19841 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,31]}])

theorem pr19891 : Nat.Prime 19891 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,13,17]}])

theorem pr19913 : Nat.Prime 19913 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,19,131]}])

theorem pr20101 : Nat.Prime 20101 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,67]}])

theorem pr20143 : Nat.Prime 20143 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,373]}])

theorem pr20219 : Nat.Prime 20219 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,919]}])

theorem pr20323 : Nat.Prime 20323 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,1129]},
    .lucas {root := 11, primeFactors := [2,3,47]}])

theorem pr20441 : Nat.Prime 20441 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,7,73]}])

theorem pr20549 : Nat.Prime 20549 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,467]}])

theorem pr20563 : Nat.Prime 20563 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,23,149]}])

theorem pr20599 : Nat.Prime 20599 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,3433]},
    .lucas {root := 5, primeFactors := [2,3,11,13]}])

theorem pr20681 : Nat.Prime 20681 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,11,47]}])

theorem pr20693 : Nat.Prime 20693 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,739]}])

theorem pr20719 : Nat.Prime 20719 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,1151]},
    .lucas {root := 17, primeFactors := [2,5,23]}])

theorem pr20849 : Nat.Prime 20849 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,1303]},
    .lucas {root := 6, primeFactors := [2,3,7,31]}])

theorem pr20963 : Nat.Prime 20963 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,47,223]}])

theorem pr21013 : Nat.Prime 21013 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,17,103]}])

theorem pr21019 : Nat.Prime 21019 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,31,113]}])

theorem pr21023 : Nat.Prime 21023 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,23,457]}])

theorem pr21031 : Nat.Prime 21031 := by
  primality (cert := .witnesses [.lucas {root := 12, primeFactors := [2,3,5,701]}])

theorem pr21067 : Nat.Prime 21067 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,3511]},
    .lucas {root := 7, primeFactors := [2,3,5,13]}])

theorem pr21121 : Nat.Prime 21121 := by
  primality (cert := .witnesses [.lucas {root := 19, primeFactors := [2,3,5,11]}])

theorem pr21149 : Nat.Prime 21149 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,17,311]}])

theorem pr21169 : Nat.Prime 21169 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,7]}])

theorem pr21211 : Nat.Prime 21211 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,7,101]}])

theorem pr21221 : Nat.Prime 21221 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,1061]},
    .lucas {root := 2, primeFactors := [2,5,53]}])

theorem pr21277 : Nat.Prime 21277 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,197]}])

theorem pr21319 : Nat.Prime 21319 := by
  primality (cert := .witnesses [.lucas {root := 14, primeFactors := [2,3,11,17,19]}])

theorem pr21341 : Nat.Prime 21341 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,11,97]}])

theorem pr21391 : Nat.Prime 21391 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,23,31]}])

theorem pr21407 : Nat.Prime 21407 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,7,11,139]}])

theorem pr21563 : Nat.Prime 21563 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,10781]},
    .lucas {root := 10, primeFactors := [2,5,7,11]}])

theorem pr21589 : Nat.Prime 21589 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,257]}])

theorem pr21661 : Nat.Prime 21661 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,19]}])

theorem pr21751 : Nat.Prime 21751 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,29]}])

theorem pr21803 : Nat.Prime 21803 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,991]}])

theorem pr21817 : Nat.Prime 21817 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,101]}])

theorem pr21991 : Nat.Prime 21991 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,733]}])

theorem pr22037 : Nat.Prime 22037 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,787]}])

theorem pr22091 : Nat.Prime 22091 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,47]}])

theorem pr22129 : Nat.Prime 22129 := by
  primality (cert := .witnesses [.lucas {root := 19, primeFactors := [2,3,461]}])

theorem pr22259 : Nat.Prime 22259 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,31,359]}])

theorem pr22343 : Nat.Prime 22343 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,11171]},
    .lucas {root := 2, primeFactors := [2,5,1117]},
    .lucas {root := 2, primeFactors := [2,3,31]}])

theorem pr22369 : Nat.Prime 22369 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,233]}])

theorem pr22397 : Nat.Prime 22397 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,509]}])

theorem pr22469 : Nat.Prime 22469 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,41,137]}])

theorem pr22531 : Nat.Prime 22531 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,751]}])

theorem pr22613 : Nat.Prime 22613 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5653]},
    .lucas {root := 5, primeFactors := [2,3,157]}])

theorem pr22669 : Nat.Prime 22669 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,1889]},
    .lucas {root := 3, primeFactors := [2,59]}])

theorem pr22697 : Nat.Prime 22697 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,2837]},
    .lucas {root := 2, primeFactors := [2,709]}])

theorem pr22963 : Nat.Prime 22963 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,43,89]}])

theorem pr22993 : Nat.Prime 22993 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,479]}])

theorem pr23011 : Nat.Prime 23011 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,13,59]}])

theorem pr23039 : Nat.Prime 23039 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,11519]},
    .lucas {root := 7, primeFactors := [2,13,443]}])

theorem pr23117 : Nat.Prime 23117 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5779]},
    .lucas {root := 2, primeFactors := [2,3,107]}])

theorem pr23297 : Nat.Prime 23297 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,13]}])

theorem pr23333 : Nat.Prime 23333 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,19,307]}])

theorem pr23371 : Nat.Prime 23371 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,19,41]}])

theorem pr23509 : Nat.Prime 23509 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,653]}])

theorem pr23537 : Nat.Prime 23537 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,1471]},
    .lucas {root := 6, primeFactors := [2,3,5,7]}])

theorem pr23677 : Nat.Prime 23677 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,1973]},
    .lucas {root := 2, primeFactors := [2,17,29]}])

theorem pr23689 : Nat.Prime 23689 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,7,47]}])

theorem pr23741 : Nat.Prime 23741 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,1187]},
    .lucas {root := 2, primeFactors := [2,593]}])

theorem pr23789 : Nat.Prime 23789 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,19,313]}])

theorem pr23831 : Nat.Prime 23831 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,5,2383]},
    .lucas {root := 5, primeFactors := [2,3,397]}])

theorem pr24023 : Nat.Prime 24023 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,12011]},
    .lucas {root := 2, primeFactors := [2,5,1201]},
    .lucas {root := 11, primeFactors := [2,3,5]}])

theorem pr24091 : Nat.Prime 24091 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,11,73]}])

theorem pr24499 : Nat.Prime 24499 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,1361]},
    .lucas {root := 3, primeFactors := [2,5,17]}])

theorem pr24593 : Nat.Prime 24593 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,29,53]}])

theorem pr24611 : Nat.Prime 24611 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,5,23,107]}])

theorem pr24733 : Nat.Prime 24733 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,229]}])

end DC1429
