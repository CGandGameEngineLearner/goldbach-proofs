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

theorem pr4663 : Nat.Prime 4663 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,37]}])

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

theorem pr4931 : Nat.Prime 4931 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,17,29]}])

theorem pr4937 : Nat.Prime 4937 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,617]}])

theorem pr4967 : Nat.Prime 4967 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,13,191]}])

theorem pr4973 : Nat.Prime 4973 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,113]}])

theorem pr4987 : Nat.Prime 4987 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,277]}])

theorem pr4999 : Nat.Prime 4999 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,17]}])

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

theorem pr5279 : Nat.Prime 5279 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,7,13,29]}])

theorem pr5297 : Nat.Prime 5297 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,331]}])

theorem pr5333 : Nat.Prime 5333 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,31,43]}])

theorem pr5393 : Nat.Prime 5393 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,337]}])

theorem pr5413 : Nat.Prime 5413 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,11,41]}])

theorem pr5417 : Nat.Prime 5417 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,677]}])

theorem pr5419 : Nat.Prime 5419 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,43]}])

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

theorem pr5653 : Nat.Prime 5653 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,157]}])

theorem pr5693 : Nat.Prime 5693 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,1423]},
    .lucas {root := 3, primeFactors := [2,3,79]}])

theorem pr5821 : Nat.Prime 5821 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,97]}])

theorem pr5953 : Nat.Prime 5953 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,31]}])

theorem pr5987 : Nat.Prime 5987 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,41,73]}])

theorem pr6029 : Nat.Prime 6029 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,137]}])

theorem pr6037 : Nat.Prime 6037 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,503]}])

theorem pr6113 : Nat.Prime 6113 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,191]}])

theorem pr6199 : Nat.Prime 6199 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,1033]},
    .lucas {root := 5, primeFactors := [2,3,43]}])

theorem pr6203 : Nat.Prime 6203 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,443]}])

theorem pr6211 : Nat.Prime 6211 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,23]}])

theorem pr6263 : Nat.Prime 6263 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,31,101]}])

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

theorem pr6481 : Nat.Prime 6481 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5]}])

theorem pr6551 : Nat.Prime 6551 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,5,131]}])

theorem pr6581 : Nat.Prime 6581 := by
  primality (cert := .witnesses [.lucas {root := 14, primeFactors := [2,5,7,47]}])

theorem pr6607 : Nat.Prime 6607 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,367]}])

theorem pr6653 : Nat.Prime 6653 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,1663]},
    .lucas {root := 3, primeFactors := [2,3,277]}])

theorem pr6673 : Nat.Prime 6673 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,139]}])

theorem pr6679 : Nat.Prime 6679 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,7,53]}])

theorem pr6691 : Nat.Prime 6691 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,223]}])

theorem pr6709 : Nat.Prime 6709 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,13,43]}])

theorem pr6781 : Nat.Prime 6781 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,113]}])

theorem pr6793 : Nat.Prime 6793 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,283]}])

theorem pr6833 : Nat.Prime 6833 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,61]}])

theorem pr6863 : Nat.Prime 6863 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,47,73]}])

theorem pr6983 : Nat.Prime 6983 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3491]},
    .lucas {root := 2, primeFactors := [2,5,349]}])

theorem pr6997 : Nat.Prime 6997 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,11,53]}])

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

theorem pr7229 : Nat.Prime 7229 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13,139]}])

theorem pr7349 : Nat.Prime 7349 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,167]}])

theorem pr7369 : Nat.Prime 7369 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,307]}])

theorem pr7433 : Nat.Prime 7433 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,929]}])

theorem pr7481 : Nat.Prime 7481 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,11,17]}])

theorem pr7487 : Nat.Prime 7487 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,19,197]}])

theorem pr7559 : Nat.Prime 7559 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3779]},
    .lucas {root := 2, primeFactors := [2,1889]},
    .lucas {root := 3, primeFactors := [2,59]}])

theorem pr7561 : Nat.Prime 7561 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,5,7]}])

theorem pr7589 : Nat.Prime 7589 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,271]}])

theorem pr7639 : Nat.Prime 7639 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,19,67]}])

theorem pr7669 : Nat.Prime 7669 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,71]}])

theorem pr7673 : Nat.Prime 7673 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,137]}])

theorem pr7687 : Nat.Prime 7687 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,7,61]}])

theorem pr7699 : Nat.Prime 7699 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,1283]},
    .lucas {root := 2, primeFactors := [2,641]}])

theorem pr7841 : Nat.Prime 7841 := by
  primality (cert := .witnesses [.lucas {root := 12, primeFactors := [2,5,7]}])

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

theorem pr8089 : Nat.Prime 8089 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,3,337]}])

theorem pr8161 : Nat.Prime 8161 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,17]}])

theorem pr8171 : Nat.Prime 8171 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,19,43]}])

theorem pr8269 : Nat.Prime 8269 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,13,53]}])

theorem pr8273 : Nat.Prime 8273 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,11,47]}])

theorem pr8419 : Nat.Prime 8419 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,23,61]}])

theorem pr8429 : Nat.Prime 8429 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,43]}])

theorem pr8513 : Nat.Prime 8513 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,7,19]}])

theorem pr8627 : Nat.Prime 8627 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,19,227]}])

theorem pr8669 : Nat.Prime 8669 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,197]}])

theorem pr8941 : Nat.Prime 8941 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,149]}])

theorem pr9011 : Nat.Prime 9011 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,17,53]}])

theorem pr9041 : Nat.Prime 9041 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,113]}])

theorem pr9137 : Nat.Prime 9137 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,571]}])

theorem pr9173 : Nat.Prime 9173 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,2293]},
    .lucas {root := 2, primeFactors := [2,3,191]}])

theorem pr9209 : Nat.Prime 9209 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,1151]},
    .lucas {root := 17, primeFactors := [2,5,23]}])

theorem pr9221 : Nat.Prime 9221 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,461]}])

theorem pr9391 : Nat.Prime 9391 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,313]}])

theorem pr9539 : Nat.Prime 9539 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,19,251]}])

theorem pr9623 : Nat.Prime 9623 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,17,283]}])

theorem pr9629 : Nat.Prime 9629 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,29,83]}])

theorem pr9739 : Nat.Prime 9739 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,541]}])

theorem pr9787 : Nat.Prime 9787 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,233]}])

theorem pr9803 : Nat.Prime 9803 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13,29]}])

theorem pr9931 : Nat.Prime 9931 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,5,331]}])

theorem pr10007 : Nat.Prime 10007 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,5003]},
    .lucas {root := 2, primeFactors := [2,41,61]}])

theorem pr10133 : Nat.Prime 10133 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,17,149]}])

theorem pr10163 : Nat.Prime 10163 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5081]},
    .lucas {root := 3, primeFactors := [2,5,127]}])

theorem pr10303 : Nat.Prime 10303 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,17,101]}])

theorem pr10459 : Nat.Prime 10459 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,83]}])

theorem pr10487 : Nat.Prime 10487 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,7,107]}])

theorem pr10559 : Nat.Prime 10559 := by
  primality (cert := .witnesses [.lucas {root := 23, primeFactors := [2,5279]},
    .lucas {root := 7, primeFactors := [2,7,13,29]}])

theorem pr10651 : Nat.Prime 10651 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,71]}])

theorem pr10771 : Nat.Prime 10771 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,359]}])

theorem pr10781 : Nat.Prime 10781 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,5,7,11]}])

theorem pr10789 : Nat.Prime 10789 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,29,31]}])

theorem pr10799 : Nat.Prime 10799 := by
  primality (cert := .witnesses [.lucas {root := 19, primeFactors := [2,5399]},
    .lucas {root := 7, primeFactors := [2,2699]},
    .lucas {root := 2, primeFactors := [2,19,71]}])

theorem pr10987 : Nat.Prime 10987 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,1831]},
    .lucas {root := 3, primeFactors := [2,3,5,61]}])

theorem pr11083 : Nat.Prime 11083 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,1847]},
    .lucas {root := 5, primeFactors := [2,13,71]}])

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

theorem pr11351 : Nat.Prime 11351 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,5,227]}])

theorem pr11369 : Nat.Prime 11369 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,29]}])

theorem pr11447 : Nat.Prime 11447 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,59,97]}])

theorem pr11467 : Nat.Prime 11467 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,7,13]}])

theorem pr11503 : Nat.Prime 11503 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,71]}])

theorem pr11813 : Nat.Prime 11813 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,2953]},
    .lucas {root := 13, primeFactors := [2,3,41]}])

theorem pr11909 : Nat.Prime 11909 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13,229]}])

theorem pr11971 : Nat.Prime 11971 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,5,7,19]}])

theorem pr12161 : Nat.Prime 12161 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,19]}])

theorem pr12211 : Nat.Prime 12211 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,11,37]}])

theorem pr12289 : Nat.Prime 12289 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3]}])

theorem pr12379 : Nat.Prime 12379 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,2063]},
    .lucas {root := 5, primeFactors := [2,1031]},
    .lucas {root := 14, primeFactors := [2,5,103]}])

theorem pr12433 : Nat.Prime 12433 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,7,37]}])

theorem pr12497 : Nat.Prime 12497 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,11,71]}])

theorem pr12517 : Nat.Prime 12517 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,7,149]}])

theorem pr12541 : Nat.Prime 12541 := by
  primality (cert := .witnesses [.lucas {root := 14, primeFactors := [2,3,5,11,19]}])

theorem pr12553 : Nat.Prime 12553 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,523]}])

theorem pr12619 : Nat.Prime 12619 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,701]}])

theorem pr12671 : Nat.Prime 12671 := by
  primality (cert := .witnesses [.lucas {root := 14, primeFactors := [2,5,7,181]}])

theorem pr12697 : Nat.Prime 12697 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,23]}])

theorem pr12907 : Nat.Prime 12907 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,239]}])

theorem pr12923 : Nat.Prime 12923 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,13,71]}])

theorem pr13001 : Nat.Prime 13001 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,13]}])

theorem pr13009 : Nat.Prime 13009 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,271]}])

theorem pr13033 : Nat.Prime 13033 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,181]}])

theorem pr13043 : Nat.Prime 13043 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,6521]},
    .lucas {root := 6, primeFactors := [2,5,163]}])

theorem pr13093 : Nat.Prime 13093 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,1091]},
    .lucas {root := 2, primeFactors := [2,5,109]}])

theorem pr13151 : Nat.Prime 13151 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,5,263]}])

theorem pr13177 : Nat.Prime 13177 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,61]}])

theorem pr13291 : Nat.Prime 13291 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,443]}])

theorem pr13367 : Nat.Prime 13367 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,41,163]}])

theorem pr13381 : Nat.Prime 13381 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,5,223]}])

theorem pr13457 : Nat.Prime 13457 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,29]}])

theorem pr13537 : Nat.Prime 13537 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,47]}])

theorem pr13577 : Nat.Prime 13577 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,1697]},
    .lucas {root := 3, primeFactors := [2,53]}])

theorem pr13627 : Nat.Prime 13627 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,757]}])

theorem pr13679 : Nat.Prime 13679 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,7,977]}])

theorem pr13697 : Nat.Prime 13697 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,107]}])

theorem pr13723 : Nat.Prime 13723 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,2287]},
    .lucas {root := 19, primeFactors := [2,3,127]}])

theorem pr13831 : Nat.Prime 13831 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,461]}])

theorem pr13879 : Nat.Prime 13879 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,257]}])

theorem pr14081 : Nat.Prime 14081 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,11]}])

theorem pr14221 : Nat.Prime 14221 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,79]}])

theorem pr14347 : Nat.Prime 14347 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,797]}])

theorem pr14387 : Nat.Prime 14387 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7193]},
    .lucas {root := 3, primeFactors := [2,29,31]}])

theorem pr14389 : Nat.Prime 14389 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,11,109]}])

theorem pr14411 : Nat.Prime 14411 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,11,131]}])

theorem pr14447 : Nat.Prime 14447 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,31,233]}])

theorem pr14741 : Nat.Prime 14741 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,11,67]}])

theorem pr14767 : Nat.Prime 14767 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,23,107]}])

theorem pr14869 : Nat.Prime 14869 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,59]}])

theorem pr14891 : Nat.Prime 14891 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,1489]},
    .lucas {root := 14, primeFactors := [2,3,31]}])

theorem pr14939 : Nat.Prime 14939 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,11,97]}])

theorem pr15031 : Nat.Prime 15031 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,167]}])

theorem pr15149 : Nat.Prime 15149 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,541]}])

theorem pr15199 : Nat.Prime 15199 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,17,149]}])

theorem pr15241 : Nat.Prime 15241 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,5,127]}])

theorem pr15277 : Nat.Prime 15277 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,19,67]}])

theorem pr15661 : Nat.Prime 15661 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,29]}])

theorem pr15761 : Nat.Prime 15761 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,197]}])

theorem pr16061 : Nat.Prime 16061 := by
  primality (cert := .witnesses [.lucas {root := 12, primeFactors := [2,5,11,73]}])

theorem pr16091 : Nat.Prime 16091 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,1609]},
    .lucas {root := 7, primeFactors := [2,3,67]}])

theorem pr16187 : Nat.Prime 16187 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,8093]},
    .lucas {root := 2, primeFactors := [2,7,17]}])

theorem pr16189 : Nat.Prime 16189 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,19,71]}])

theorem pr16231 : Nat.Prime 16231 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,541]}])

theorem pr16411 : Nat.Prime 16411 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,547]}])

theorem pr16453 : Nat.Prime 16453 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,457]}])

theorem pr16477 : Nat.Prime 16477 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,1373]},
    .lucas {root := 2, primeFactors := [2,7]}])

theorem pr16619 : Nat.Prime 16619 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,1187]},
    .lucas {root := 2, primeFactors := [2,593]}])

theorem pr16741 : Nat.Prime 16741 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,31]}])

theorem pr16759 : Nat.Prime 16759 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,19]}])

theorem pr16921 : Nat.Prime 16921 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,3,5,47]}])

theorem pr16987 : Nat.Prime 16987 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,19,149]}])

theorem pr17107 : Nat.Prime 17107 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,2851]},
    .lucas {root := 2, primeFactors := [2,3,5,19]}])

theorem pr17257 : Nat.Prime 17257 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,719]}])

theorem pr17419 : Nat.Prime 17419 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,2903]},
    .lucas {root := 5, primeFactors := [2,1451]},
    .lucas {root := 2, primeFactors := [2,5,29]}])

theorem pr17443 : Nat.Prime 17443 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,17,19]}])

theorem pr17489 : Nat.Prime 17489 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,1093]},
    .lucas {root := 5, primeFactors := [2,3,7,13]}])

theorem pr17539 : Nat.Prime 17539 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,37,79]}])

theorem pr17657 : Nat.Prime 17657 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,2207]},
    .lucas {root := 5, primeFactors := [2,1103]},
    .lucas {root := 5, primeFactors := [2,19,29]}])

theorem pr17669 : Nat.Prime 17669 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,631]}])

theorem pr17683 : Nat.Prime 17683 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,7,421]}])

theorem pr17747 : Nat.Prime 17747 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,19,467]}])

theorem pr17761 : Nat.Prime 17761 := by
  primality (cert := .witnesses [.lucas {root := 19, primeFactors := [2,3,5,37]}])

theorem pr17837 : Nat.Prime 17837 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,13]}])

theorem pr17839 : Nat.Prime 17839 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,991]}])

theorem pr17903 : Nat.Prime 17903 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,8951]},
    .lucas {root := 13, primeFactors := [2,5,179]}])

theorem pr17989 : Nat.Prime 17989 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,1499]},
    .lucas {root := 2, primeFactors := [2,7,107]}])

theorem pr18013 : Nat.Prime 18013 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,19,79]}])

theorem pr18149 : Nat.Prime 18149 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13,349]}])

theorem pr18233 : Nat.Prime 18233 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,43,53]}])

theorem pr18269 : Nat.Prime 18269 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,4567]},
    .lucas {root := 3, primeFactors := [2,3,761]}])

theorem pr18397 : Nat.Prime 18397 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,7,73]}])

theorem pr18451 : Nat.Prime 18451 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,41]}])

theorem pr18587 : Nat.Prime 18587 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,9293]},
    .lucas {root := 2, primeFactors := [2,23,101]}])

theorem pr18679 : Nat.Prime 18679 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,11,283]}])

theorem pr18757 : Nat.Prime 18757 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,521]}])

theorem pr18773 : Nat.Prime 18773 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13,19]}])

theorem pr18869 : Nat.Prime 18869 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,53,89]}])

theorem pr19207 : Nat.Prime 19207 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,11,97]}])

theorem pr19231 : Nat.Prime 19231 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,641]}])

theorem pr19237 : Nat.Prime 19237 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,229]}])

theorem pr19249 : Nat.Prime 19249 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,401]}])

theorem pr19259 : Nat.Prime 19259 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,9629]},
    .lucas {root := 2, primeFactors := [2,29,83]}])

theorem pr19319 : Nat.Prime 19319 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,13,743]}])

theorem pr19447 : Nat.Prime 19447 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,463]}])

theorem pr19477 : Nat.Prime 19477 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,541]}])

theorem pr19553 : Nat.Prime 19553 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,13,47]}])

theorem pr19609 : Nat.Prime 19609 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,19,43]}])

theorem pr19699 : Nat.Prime 19699 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,7,67]}])

theorem pr19861 : Nat.Prime 19861 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,5,331]}])

theorem pr19913 : Nat.Prime 19913 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,19,131]}])

theorem pr20071 : Nat.Prime 20071 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,223]}])

theorem pr20147 : Nat.Prime 20147 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,7,1439]},
    .lucas {root := 7, primeFactors := [2,719]}])

theorem pr20177 : Nat.Prime 20177 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,13,97]}])

theorem pr20219 : Nat.Prime 20219 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,919]}])

theorem pr20549 : Nat.Prime 20549 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,467]}])

theorem pr20563 : Nat.Prime 20563 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,23,149]}])

theorem pr20849 : Nat.Prime 20849 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,1303]},
    .lucas {root := 6, primeFactors := [2,3,7,31]}])

theorem pr21011 : Nat.Prime 21011 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,11,191]}])

theorem pr21031 : Nat.Prime 21031 := by
  primality (cert := .witnesses [.lucas {root := 12, primeFactors := [2,3,5,701]}])

theorem pr21139 : Nat.Prime 21139 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,13,271]}])

theorem pr21149 : Nat.Prime 21149 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,17,311]}])

theorem pr21221 : Nat.Prime 21221 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,1061]},
    .lucas {root := 2, primeFactors := [2,5,53]}])

theorem pr21323 : Nat.Prime 21323 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,7,1523]},
    .lucas {root := 2, primeFactors := [2,761]}])

theorem pr21391 : Nat.Prime 21391 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,23,31]}])

theorem pr21767 : Nat.Prime 21767 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,10883]},
    .lucas {root := 2, primeFactors := [2,5441]},
    .lucas {root := 3, primeFactors := [2,5,17]}])

theorem pr21787 : Nat.Prime 21787 := by
  primality (cert := .witnesses [.lucas {root := 23, primeFactors := [2,3,3631]},
    .lucas {root := 15, primeFactors := [2,3,5,11]}])

theorem pr21803 : Nat.Prime 21803 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,991]}])

theorem pr21817 : Nat.Prime 21817 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,101]}])

theorem pr22027 : Nat.Prime 22027 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,3671]},
    .lucas {root := 13, primeFactors := [2,5,367]}])

theorem pr22129 : Nat.Prime 22129 := by
  primality (cert := .witnesses [.lucas {root := 19, primeFactors := [2,3,461]}])

theorem pr22259 : Nat.Prime 22259 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,31,359]}])

theorem pr22279 : Nat.Prime 22279 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,47,79]}])

theorem pr22381 : Nat.Prime 22381 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,5,373]}])

theorem pr22469 : Nat.Prime 22469 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,41,137]}])

theorem pr22531 : Nat.Prime 22531 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,751]}])

theorem pr22769 : Nat.Prime 22769 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,1423]},
    .lucas {root := 3, primeFactors := [2,3,79]}])

theorem pr22811 : Nat.Prime 22811 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,2281]},
    .lucas {root := 7, primeFactors := [2,3,5,19]}])

theorem pr22901 : Nat.Prime 22901 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,229]}])

theorem pr22963 : Nat.Prime 22963 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,43,89]}])

theorem pr22993 : Nat.Prime 22993 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,479]}])

theorem pr23003 : Nat.Prime 23003 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,31,53]}])

theorem pr23029 : Nat.Prime 23029 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,19,101]}])

theorem pr23063 : Nat.Prime 23063 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,13,887]}])

theorem pr23203 : Nat.Prime 23203 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,1289]},
    .lucas {root := 6, primeFactors := [2,7,23]}])

theorem pr23297 : Nat.Prime 23297 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,13]}])

theorem pr23333 : Nat.Prime 23333 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,19,307]}])

theorem pr23563 : Nat.Prime 23563 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,11,17]}])

theorem pr23627 : Nat.Prime 23627 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11813]},
    .lucas {root := 2, primeFactors := [2,2953]},
    .lucas {root := 13, primeFactors := [2,3,41]}])

theorem pr23677 : Nat.Prime 23677 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,1973]},
    .lucas {root := 2, primeFactors := [2,17,29]}])

theorem pr23833 : Nat.Prime 23833 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,331]}])

theorem pr23873 : Nat.Prime 23873 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,373]}])

theorem pr23893 : Nat.Prime 23893 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,11,181]}])

theorem pr23981 : Nat.Prime 23981 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,11,109]}])

theorem pr24023 : Nat.Prime 24023 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,12011]},
    .lucas {root := 2, primeFactors := [2,5,1201]},
    .lucas {root := 11, primeFactors := [2,3,5]}])

theorem pr24043 : Nat.Prime 24043 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,4007]},
    .lucas {root := 5, primeFactors := [2,2003]},
    .lucas {root := 5, primeFactors := [2,7,11,13]}])

theorem pr24077 : Nat.Prime 24077 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13,463]}])

theorem pr24443 : Nat.Prime 24443 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,101]}])

theorem pr24919 : Nat.Prime 24919 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,4153]},
    .lucas {root := 5, primeFactors := [2,3,173]}])

theorem pr25147 : Nat.Prime 25147 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,11,127]}])

theorem pr25183 : Nat.Prime 25183 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,1399]},
    .lucas {root := 13, primeFactors := [2,3,233]}])

theorem pr25303 : Nat.Prime 25303 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,4217]},
    .lucas {root := 3, primeFactors := [2,17,31]}])

theorem pr25321 : Nat.Prime 25321 := by
  primality (cert := .witnesses [.lucas {root := 19, primeFactors := [2,3,5,211]}])

theorem pr25463 : Nat.Prime 25463 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,29,439]}])

theorem pr25799 : Nat.Prime 25799 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,12899]},
    .lucas {root := 2, primeFactors := [2,6449]},
    .lucas {root := 3, primeFactors := [2,13,31]}])

theorem pr26171 : Nat.Prime 26171 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,2617]},
    .lucas {root := 5, primeFactors := [2,3,109]}])

theorem pr26489 : Nat.Prime 26489 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,11,43]}])

theorem pr26513 : Nat.Prime 26513 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,1657]},
    .lucas {root := 11, primeFactors := [2,3,23]}])

theorem pr26557 : Nat.Prime 26557 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,2213]},
    .lucas {root := 2, primeFactors := [2,7,79]}])

theorem pr26647 : Nat.Prime 26647 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,4441]},
    .lucas {root := 21, primeFactors := [2,3,5,37]}])

theorem pr26711 : Nat.Prime 26711 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,5,2671]},
    .lucas {root := 7, primeFactors := [2,3,5,89]}])

theorem pr26839 : Nat.Prime 26839 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,71]}])

theorem pr26863 : Nat.Prime 26863 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,11,37]}])

theorem pr26927 : Nat.Prime 26927 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,13463]},
    .lucas {root := 5, primeFactors := [2,53,127]}])

theorem pr26981 : Nat.Prime 26981 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,19,71]}])

theorem pr27011 : Nat.Prime 27011 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,37,73]}])

theorem pr27067 : Nat.Prime 27067 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,13,347]}])

theorem pr27109 : Nat.Prime 27109 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,251]}])

theorem pr27337 : Nat.Prime 27337 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,17,67]}])

theorem pr27673 : Nat.Prime 27673 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,1153]},
    .lucas {root := 5, primeFactors := [2,3]}])

theorem pr27743 : Nat.Prime 27743 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,11,13,97]}])

theorem pr27749 : Nat.Prime 27749 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,991]}])

theorem pr27763 : Nat.Prime 27763 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,661]}])

theorem pr27773 : Nat.Prime 27773 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,53,131]}])

theorem pr27823 : Nat.Prime 27823 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,4637]},
    .lucas {root := 2, primeFactors := [2,19,61]}])

theorem pr27883 : Nat.Prime 27883 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,1549]},
    .lucas {root := 2, primeFactors := [2,3,43]}])

theorem pr27893 : Nat.Prime 27893 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,19,367]}])

theorem pr28051 : Nat.Prime 28051 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,11,17]}])

theorem pr28109 : Nat.Prime 28109 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7027]},
    .lucas {root := 2, primeFactors := [2,3,1171]},
    .lucas {root := 2, primeFactors := [2,3,5,13]}])

theorem pr28621 : Nat.Prime 28621 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,5,53]}])

theorem pr28657 : Nat.Prime 28657 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,199]}])

theorem pr28909 : Nat.Prime 28909 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,11,73]}])

theorem pr29017 : Nat.Prime 29017 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,13,31]}])

theorem pr29101 : Nat.Prime 29101 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,97]}])

theorem pr29191 : Nat.Prime 29191 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,7,139]}])

theorem pr29401 : Nat.Prime 29401 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,5,7]}])

theorem pr29429 : Nat.Prime 29429 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,1051]},
    .lucas {root := 7, primeFactors := [2,3,5,7]}])

theorem pr29641 : Nat.Prime 29641 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,13,19]}])

theorem pr29663 : Nat.Prime 29663 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,14831]},
    .lucas {root := 11, primeFactors := [2,5,1483]},
    .lucas {root := 2, primeFactors := [2,3,13,19]}])

theorem pr30047 : Nat.Prime 30047 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,83,181]}])

theorem pr30553 : Nat.Prime 30553 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,19,67]}])

theorem pr30637 : Nat.Prime 30637 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,23,37]}])

theorem pr30869 : Nat.Prime 30869 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7717]},
    .lucas {root := 2, primeFactors := [2,3,643]}])

theorem pr30881 : Nat.Prime 30881 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,193]}])

theorem pr31039 : Nat.Prime 31039 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,7,739]}])

theorem pr31081 : Nat.Prime 31081 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,5,7,37]}])

theorem pr31183 : Nat.Prime 31183 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5197]},
    .lucas {root := 7, primeFactors := [2,3,433]}])

theorem pr31189 : Nat.Prime 31189 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,23,113]}])

theorem pr31231 : Nat.Prime 31231 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,347]}])

theorem pr31253 : Nat.Prime 31253 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13,601]}])

theorem pr31267 : Nat.Prime 31267 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,193]}])

theorem pr31337 : Nat.Prime 31337 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3917]},
    .lucas {root := 2, primeFactors := [2,11,89]}])

theorem pr31489 : Nat.Prime 31489 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,41]}])

theorem pr31511 : Nat.Prime 31511 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,5,23,137]}])

theorem pr31543 : Nat.Prime 31543 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,751]}])

end DC1429
