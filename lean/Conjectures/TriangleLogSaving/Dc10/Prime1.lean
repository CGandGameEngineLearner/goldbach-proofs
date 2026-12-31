import Mathlib
namespace DC1429

theorem pr31649 : Nat.Prime 31649 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,23,43]}])

theorem pr31729 : Nat.Prime 31729 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,661]}])

theorem pr31771 : Nat.Prime 31771 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,5,353]}])

theorem pr32003 : Nat.Prime 32003 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,16001]},
    .lucas {root := 3, primeFactors := [2,5]}])

theorem pr32051 : Nat.Prime 32051 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,5,641]}])

theorem pr32323 : Nat.Prime 32323 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5387]},
    .lucas {root := 2, primeFactors := [2,2693]},
    .lucas {root := 2, primeFactors := [2,673]}])

theorem pr32411 : Nat.Prime 32411 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,7,463]}])

theorem pr32561 : Nat.Prime 32561 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,11,37]}])

theorem pr32587 : Nat.Prime 32587 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5431]},
    .lucas {root := 3, primeFactors := [2,3,5,181]}])

theorem pr32749 : Nat.Prime 32749 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,2729]},
    .lucas {root := 3, primeFactors := [2,11,31]}])

theorem pr32803 : Nat.Prime 32803 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,7,11,71]}])

theorem pr32843 : Nat.Prime 32843 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,16421]},
    .lucas {root := 2, primeFactors := [2,5,821]}])

theorem pr33547 : Nat.Prime 33547 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5591]},
    .lucas {root := 11, primeFactors := [2,5,13,43]}])

theorem pr33569 : Nat.Prime 33569 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,1049]},
    .lucas {root := 3, primeFactors := [2,131]}])

theorem pr33851 : Nat.Prime 33851 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,677]}])

theorem pr34123 : Nat.Prime 34123 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,11,47]}])

theorem pr34141 : Nat.Prime 34141 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,569]}])

theorem pr34183 : Nat.Prime 34183 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,211]}])

theorem pr34213 : Nat.Prime 34213 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,2851]},
    .lucas {root := 2, primeFactors := [2,3,5,19]}])

theorem pr34337 : Nat.Prime 34337 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,29,37]}])

theorem pr34367 : Nat.Prime 34367 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,17183]},
    .lucas {root := 5, primeFactors := [2,11,71]}])

theorem pr34421 : Nat.Prime 34421 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,1721]},
    .lucas {root := 3, primeFactors := [2,5,43]}])

theorem pr34583 : Nat.Prime 34583 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,17291]},
    .lucas {root := 6, primeFactors := [2,5,7,13,19]}])

theorem pr34883 : Nat.Prime 34883 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,107,163]}])

theorem pr34939 : Nat.Prime 34939 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,647]}])

theorem pr34949 : Nat.Prime 34949 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,8737]},
    .lucas {root := 5, primeFactors := [2,3,7,13]}])

theorem pr35129 : Nat.Prime 35129 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,4391]},
    .lucas {root := 14, primeFactors := [2,5,439]}])

theorem pr35159 : Nat.Prime 35159 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,17579]},
    .lucas {root := 2, primeFactors := [2,11,17,47]}])

theorem pr35419 : Nat.Prime 35419 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5903]},
    .lucas {root := 5, primeFactors := [2,13,227]}])

theorem pr35509 : Nat.Prime 35509 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,11,269]}])

theorem pr35731 : Nat.Prime 35731 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,397]}])

theorem pr35803 : Nat.Prime 35803 := by
  primality (cert := .witnesses [.lucas {root := 14, primeFactors := [2,3,13,17]}])

theorem pr35933 : Nat.Prime 35933 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13,691]}])

theorem pr35993 : Nat.Prime 35993 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,11,409]}])

theorem pr36037 : Nat.Prime 36037 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,11,13]}])

theorem pr36073 : Nat.Prime 36073 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,167]}])

theorem pr36241 : Nat.Prime 36241 := by
  primality (cert := .witnesses [.lucas {root := 19, primeFactors := [2,3,5,151]}])

theorem pr36307 : Nat.Prime 36307 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,2017]},
    .lucas {root := 5, primeFactors := [2,3,7]}])

theorem pr36343 : Nat.Prime 36343 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,673]}])

theorem pr36383 : Nat.Prime 36383 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,18191]},
    .lucas {root := 29, primeFactors := [2,5,17,107]}])

theorem pr36497 : Nat.Prime 36497 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,2281]},
    .lucas {root := 7, primeFactors := [2,3,5,19]}])

theorem pr36559 : Nat.Prime 36559 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,677]}])

theorem pr36809 : Nat.Prime 36809 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,43,107]}])

theorem pr36973 : Nat.Prime 36973 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,13,79]}])

theorem pr37019 : Nat.Prime 37019 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,83,223]}])

theorem pr37021 : Nat.Prime 37021 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,617]}])

theorem pr37061 : Nat.Prime 37061 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,17,109]}])

theorem pr37097 : Nat.Prime 37097 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,4637]},
    .lucas {root := 2, primeFactors := [2,19,61]}])

theorem pr37253 : Nat.Prime 37253 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,67,139]}])

theorem pr37339 : Nat.Prime 37339 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,127]}])

theorem pr37831 : Nat.Prime 37831 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,13,97]}])

theorem pr37861 : Nat.Prime 37861 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,631]}])

theorem pr38113 : Nat.Prime 38113 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,397]}])

theorem pr38153 : Nat.Prime 38153 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,19,251]}])

theorem pr38317 : Nat.Prime 38317 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,31,103]}])

theorem pr38329 : Nat.Prime 38329 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,1597]},
    .lucas {root := 11, primeFactors := [2,3,7,19]}])

theorem pr38833 : Nat.Prime 38833 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,809]}])

theorem pr38917 : Nat.Prime 38917 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,23,47]}])

theorem pr38953 : Nat.Prime 38953 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,541]}])

theorem pr39181 : Nat.Prime 39181 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,653]}])

theorem pr39227 : Nat.Prime 39227 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,1783]},
    .lucas {root := 10, primeFactors := [2,3,11]}])

theorem pr40031 : Nat.Prime 40031 := by
  primality (cert := .witnesses [.lucas {root := 19, primeFactors := [2,5,4003]},
    .lucas {root := 2, primeFactors := [2,3,23,29]}])

theorem pr40189 : Nat.Prime 40189 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,17,197]}])

theorem pr40231 : Nat.Prime 40231 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,149]}])

theorem pr40343 : Nat.Prime 40343 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,23,877]}])

theorem pr40471 : Nat.Prime 40471 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,19,71]}])

theorem pr40841 : Nat.Prime 40841 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,1021]}])

theorem pr40961 : Nat.Prime 40961 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5]}])

theorem pr41131 : Nat.Prime 41131 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,5,457]}])

theorem pr41143 : Nat.Prime 41143 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,6857]},
    .lucas {root := 3, primeFactors := [2,857]}])

theorem pr41177 : Nat.Prime 41177 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5147]},
    .lucas {root := 2, primeFactors := [2,31,83]}])

theorem pr41189 : Nat.Prime 41189 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,1471]},
    .lucas {root := 6, primeFactors := [2,3,5,7]}])

theorem pr41617 : Nat.Prime 41617 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,17]}])

theorem pr41627 : Nat.Prime 41627 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13,1601]},
    .lucas {root := 3, primeFactors := [2,5]}])

theorem pr41681 : Nat.Prime 41681 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,521]}])

theorem pr41911 : Nat.Prime 41911 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,11,127]}])

theorem pr41941 : Nat.Prime 41941 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,233]}])

theorem pr42101 : Nat.Prime 42101 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,421]}])

theorem pr42293 : Nat.Prime 42293 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,97,109]}])

theorem pr42307 : Nat.Prime 42307 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,11,641]}])

theorem pr42403 : Nat.Prime 42403 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,37,191]}])

theorem pr42467 : Nat.Prime 42467 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,17,1249]},
    .lucas {root := 7, primeFactors := [2,3,13]}])

theorem pr42571 : Nat.Prime 42571 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,11,43]}])

theorem pr42577 : Nat.Prime 42577 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,887]}])

theorem pr42863 : Nat.Prime 42863 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,29,739]}])

theorem pr42899 : Nat.Prime 42899 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,89,241]}])

theorem pr43609 : Nat.Prime 43609 := by
  primality (cert := .witnesses [.lucas {root := 14, primeFactors := [2,3,23,79]}])

theorem pr43613 : Nat.Prime 43613 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,10903]},
    .lucas {root := 3, primeFactors := [2,3,23,79]}])

theorem pr43717 : Nat.Prime 43717 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,3643]},
    .lucas {root := 2, primeFactors := [2,3,607]}])

theorem pr44053 : Nat.Prime 44053 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,3671]},
    .lucas {root := 13, primeFactors := [2,5,367]}])

theorem pr44129 : Nat.Prime 44129 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,197]}])

theorem pr44281 : Nat.Prime 44281 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,41]}])

theorem pr44357 : Nat.Prime 44357 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13,853]}])

theorem pr44617 : Nat.Prime 44617 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,11,13]}])

theorem pr44657 : Nat.Prime 44657 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,2791]},
    .lucas {root := 6, primeFactors := [2,3,5,31]}])

theorem pr44687 : Nat.Prime 44687 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,22343]},
    .lucas {root := 5, primeFactors := [2,11171]},
    .lucas {root := 2, primeFactors := [2,5,1117]},
    .lucas {root := 2, primeFactors := [2,3,31]}])

theorem pr44711 : Nat.Prime 44711 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,5,17,263]}])

theorem pr44771 : Nat.Prime 44771 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,11,37]}])

theorem pr44867 : Nat.Prime 44867 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,22433]},
    .lucas {root := 3, primeFactors := [2,701]}])

theorem pr45013 : Nat.Prime 45013 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,11,31]}])

theorem pr45329 : Nat.Prime 45329 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,2833]},
    .lucas {root := 5, primeFactors := [2,3,59]}])

theorem pr45943 : Nat.Prime 45943 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,13,19,31]}])

theorem pr46199 : Nat.Prime 46199 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,23099]},
    .lucas {root := 2, primeFactors := [2,11549]},
    .lucas {root := 2, primeFactors := [2,2887]},
    .lucas {root := 5, primeFactors := [2,3,13,37]}])

theorem pr46237 : Nat.Prime 46237 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,3853]},
    .lucas {root := 2, primeFactors := [2,3,107]}])

theorem pr46337 : Nat.Prime 46337 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,181]}])

theorem pr46601 : Nat.Prime 46601 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,233]}])

theorem pr46679 : Nat.Prime 46679 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,23339]},
    .lucas {root := 2, primeFactors := [2,7,1667]},
    .lucas {root := 2, primeFactors := [2,7,17]}])

theorem pr46829 : Nat.Prime 46829 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,23,509]}])

theorem pr47161 : Nat.Prime 47161 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,3,5,131]}])

theorem pr47431 : Nat.Prime 47431 := by
  primality (cert := .witnesses [.lucas {root := 12, primeFactors := [2,3,5,17,31]}])

theorem pr47741 : Nat.Prime 47741 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,7,11,31]}])

theorem pr48131 : Nat.Prime 48131 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,4813]},
    .lucas {root := 2, primeFactors := [2,3,401]}])

theorem pr48299 : Nat.Prime 48299 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,19,31,41]}])

theorem pr48383 : Nat.Prime 48383 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,17,1423]},
    .lucas {root := 3, primeFactors := [2,3,79]}])

theorem pr48413 : Nat.Prime 48413 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,13,19]}])

theorem pr48593 : Nat.Prime 48593 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3037]},
    .lucas {root := 2, primeFactors := [2,3,11,23]}])

theorem pr48647 : Nat.Prime 48647 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,13,1871]},
    .lucas {root := 14, primeFactors := [2,5,11,17]}])

theorem pr48859 : Nat.Prime 48859 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,17,479]}])

theorem pr49103 : Nat.Prime 49103 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,24551]},
    .lucas {root := 7, primeFactors := [2,5,491]}])

theorem pr49109 : Nat.Prime 49109 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,12277]},
    .lucas {root := 2, primeFactors := [2,3,11,31]}])

theorem pr49211 : Nat.Prime 49211 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,7,19,37]}])

theorem pr49597 : Nat.Prime 49597 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,4133]},
    .lucas {root := 2, primeFactors := [2,1033]},
    .lucas {root := 5, primeFactors := [2,3,43]}])

theorem pr49757 : Nat.Prime 49757 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,1777]},
    .lucas {root := 5, primeFactors := [2,3,37]}])

theorem pr49811 : Nat.Prime 49811 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,5,17,293]}])

theorem pr49991 : Nat.Prime 49991 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,5,4999]},
    .lucas {root := 3, primeFactors := [2,3,7,17]}])

theorem pr49993 : Nat.Prime 49993 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,2083]},
    .lucas {root := 2, primeFactors := [2,3,347]}])

theorem pr50221 : Nat.Prime 50221 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,5,31]}])

theorem pr50263 : Nat.Prime 50263 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,8377]},
    .lucas {root := 5, primeFactors := [2,3,349]}])

theorem pr50359 : Nat.Prime 50359 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,11,109]}])

theorem pr50383 : Nat.Prime 50383 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,311]}])

theorem pr50423 : Nat.Prime 50423 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,17,1483]},
    .lucas {root := 2, primeFactors := [2,3,13,19]}])

theorem pr50513 : Nat.Prime 50513 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,11,41]}])

theorem pr50773 : Nat.Prime 50773 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,4231]},
    .lucas {root := 3, primeFactors := [2,3,5,47]}])

theorem pr50777 : Nat.Prime 50777 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,11,577]}])

theorem pr50893 : Nat.Prime 50893 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,4241]},
    .lucas {root := 3, primeFactors := [2,5,53]}])

theorem pr51229 : Nat.Prime 51229 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,1423]},
    .lucas {root := 3, primeFactors := [2,3,79]}])

theorem pr51241 : Nat.Prime 51241 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,3,5,7,61]}])

theorem pr51383 : Nat.Prime 51383 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,23,1117]},
    .lucas {root := 2, primeFactors := [2,3,31]}])

theorem pr51607 : Nat.Prime 51607 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,47,61]}])

theorem pr51631 : Nat.Prime 51631 := by
  primality (cert := .witnesses [.lucas {root := 15, primeFactors := [2,3,5,1721]},
    .lucas {root := 3, primeFactors := [2,5,43]}])

theorem pr51749 : Nat.Prime 51749 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,17,761]}])

theorem pr51803 : Nat.Prime 51803 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,59,439]}])

theorem pr51829 : Nat.Prime 51829 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,617]}])

theorem pr51893 : Nat.Prime 51893 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,12973]},
    .lucas {root := 14, primeFactors := [2,3,23,47]}])

theorem pr51941 : Nat.Prime 51941 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,7,53]}])

theorem pr51991 : Nat.Prime 51991 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,1733]},
    .lucas {root := 2, primeFactors := [2,433]}])

theorem pr52321 : Nat.Prime 52321 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,3,5,109]}])

theorem pr52517 : Nat.Prime 52517 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,19,691]}])

theorem pr52747 : Nat.Prime 52747 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,59,149]}])

theorem pr53171 : Nat.Prime 53171 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,13,409]}])

theorem pr53353 : Nat.Prime 53353 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,13,19]}])

theorem pr53377 : Nat.Prime 53377 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,139]}])

theorem pr53381 : Nat.Prime 53381 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,17,157]}])

theorem pr53881 : Nat.Prime 53881 := by
  primality (cert := .witnesses [.lucas {root := 31, primeFactors := [2,3,5,449]}])

theorem pr53959 : Nat.Prime 53959 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,17,23]}])

theorem pr54101 : Nat.Prime 54101 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,541]}])

theorem pr54277 : Nat.Prime 54277 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,4523]},
    .lucas {root := 5, primeFactors := [2,7,17,19]}])

theorem pr54469 : Nat.Prime 54469 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,17,89]}])

theorem pr54583 : Nat.Prime 54583 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,11,827]}])

theorem pr54629 : Nat.Prime 54629 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,1951]},
    .lucas {root := 3, primeFactors := [2,3,5,13]}])

theorem pr54709 : Nat.Prime 54709 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,47,97]}])

theorem pr54979 : Nat.Prime 54979 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,11,17]}])

theorem pr55147 : Nat.Prime 55147 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,7,13,101]}])

theorem pr55229 : Nat.Prime 55229 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13807]},
    .lucas {root := 5, primeFactors := [2,3,13,59]}])

theorem pr55711 : Nat.Prime 55711 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,619]}])

theorem pr55799 : Nat.Prime 55799 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,23,1213]},
    .lucas {root := 2, primeFactors := [2,3,101]}])

theorem pr55819 : Nat.Prime 55819 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,443]}])

theorem pr55829 : Nat.Prime 55829 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,17,821]}])

theorem pr55897 : Nat.Prime 55897 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,17,137]}])

theorem pr55997 : Nat.Prime 55997 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13999]},
    .lucas {root := 3, primeFactors := [2,3,2333]},
    .lucas {root := 2, primeFactors := [2,11,53]}])

theorem pr56099 : Nat.Prime 56099 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,4007]},
    .lucas {root := 5, primeFactors := [2,2003]},
    .lucas {root := 5, primeFactors := [2,7,11,13]}])

theorem pr56359 : Nat.Prime 56359 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,31,101]}])

theorem pr56393 : Nat.Prime 56393 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,19,53]}])

theorem pr56417 : Nat.Prime 56417 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,41,43]}])

theorem pr56479 : Nat.Prime 56479 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,9413]},
    .lucas {root := 3, primeFactors := [2,13,181]}])

theorem pr56821 : Nat.Prime 56821 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,947]}])

theorem pr56843 : Nat.Prime 56843 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,97,293]}])

theorem pr56911 : Nat.Prime 56911 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,7,271]}])

theorem pr57041 : Nat.Prime 57041 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,5,23,31]}])

theorem pr57073 : Nat.Prime 57073 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,29,41]}])

theorem pr57131 : Nat.Prime 57131 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,29,197]}])

theorem pr57221 : Nat.Prime 57221 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,2861]},
    .lucas {root := 2, primeFactors := [2,5,11,13]}])

theorem pr57331 : Nat.Prime 57331 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,7,13]}])

theorem pr57493 : Nat.Prime 57493 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,1597]},
    .lucas {root := 11, primeFactors := [2,3,7,19]}])

theorem pr57641 : Nat.Prime 57641 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,11,131]}])

theorem pr57791 : Nat.Prime 57791 := by
  primality (cert := .witnesses [.lucas {root := 26, primeFactors := [2,5,5779]},
    .lucas {root := 2, primeFactors := [2,3,107]}])

theorem pr57947 : Nat.Prime 57947 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,7,4139]},
    .lucas {root := 2, primeFactors := [2,2069]},
    .lucas {root := 2, primeFactors := [2,11,47]}])

theorem pr58169 : Nat.Prime 58169 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,11,661]}])

theorem pr58391 : Nat.Prime 58391 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,5,5839]},
    .lucas {root := 6, primeFactors := [2,3,7,139]}])

theorem pr58417 : Nat.Prime 58417 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,1217]},
    .lucas {root := 3, primeFactors := [2,19]}])

theorem pr58439 : Nat.Prime 58439 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,61,479]}])

theorem pr58453 : Nat.Prime 58453 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,4871]},
    .lucas {root := 11, primeFactors := [2,5,487]}])

theorem pr58543 : Nat.Prime 58543 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,11,887]}])

theorem pr58741 : Nat.Prime 58741 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,11,89]}])

theorem pr58787 : Nat.Prime 58787 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,13,17,19]}])

theorem pr59107 : Nat.Prime 59107 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,9851]},
    .lucas {root := 2, primeFactors := [2,5,197]}])

theorem pr59209 : Nat.Prime 59209 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,2467]},
    .lucas {root := 2, primeFactors := [2,3,137]}])

theorem pr59659 : Nat.Prime 59659 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,61,163]}])

theorem pr60017 : Nat.Prime 60017 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,11,31]}])

theorem pr60083 : Nat.Prime 60083 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,2731]},
    .lucas {root := 3, primeFactors := [2,3,5,7,13]}])

theorem pr60139 : Nat.Prime 60139 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,13,257]}])

theorem pr60343 : Nat.Prime 60343 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,89,113]}])

theorem pr60539 : Nat.Prime 60539 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,30269]},
    .lucas {root := 3, primeFactors := [2,7,23,47]}])

theorem pr60589 : Nat.Prime 60589 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,11,17]}])

theorem pr60727 : Nat.Prime 60727 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,29,349]}])

theorem pr60901 : Nat.Prime 60901 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,7,29]}])

theorem pr61211 : Nat.Prime 61211 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,6121]},
    .lucas {root := 7, primeFactors := [2,3,5,17]}])

theorem pr61339 : Nat.Prime 61339 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,10223]},
    .lucas {root := 5, primeFactors := [2,19,269]}])

theorem pr61409 : Nat.Prime 61409 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,19,101]}])

theorem pr61441 : Nat.Prime 61441 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,3,5]}])

theorem pr61507 : Nat.Prime 61507 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,17,67]}])

theorem pr61643 : Nat.Prime 61643 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,17,37]}])

theorem pr61681 : Nat.Prime 61681 := by
  primality (cert := .witnesses [.lucas {root := 29, primeFactors := [2,3,5,257]}])

theorem pr61987 : Nat.Prime 61987 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,10331]},
    .lucas {root := 2, primeFactors := [2,5,1033]},
    .lucas {root := 5, primeFactors := [2,3,43]}])

theorem pr62003 : Nat.Prime 62003 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,29,1069]},
    .lucas {root := 6, primeFactors := [2,3,89]}])

theorem pr62303 : Nat.Prime 62303 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,31151]},
    .lucas {root := 7, primeFactors := [2,5,7,89]}])

theorem pr62347 : Nat.Prime 62347 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,10391]},
    .lucas {root := 19, primeFactors := [2,5,1039]},
    .lucas {root := 3, primeFactors := [2,3,173]}])

theorem pr62473 : Nat.Prime 62473 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,19,137]}])

theorem pr62497 : Nat.Prime 62497 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,7,31]}])

theorem pr62723 : Nat.Prime 62723 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,2851]},
    .lucas {root := 2, primeFactors := [2,3,5,19]}])

theorem pr63331 : Nat.Prime 63331 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,2111]},
    .lucas {root := 7, primeFactors := [2,5,211]}])

theorem pr63863 : Nat.Prime 63863 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,37,863]}])

theorem pr63901 : Nat.Prime 63901 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,71]}])

theorem pr63977 : Nat.Prime 63977 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,11,727]}])

theorem pr63997 : Nat.Prime 63997 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5333]},
    .lucas {root := 2, primeFactors := [2,31,43]}])

theorem pr64223 : Nat.Prime 64223 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,163,197]}])

theorem pr64433 : Nat.Prime 64433 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,4027]},
    .lucas {root := 3, primeFactors := [2,3,11,61]}])

theorem pr64591 : Nat.Prime 64591 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,2153]},
    .lucas {root := 3, primeFactors := [2,269]}])

theorem pr64609 : Nat.Prime 64609 := by
  primality (cert := .witnesses [.lucas {root := 35, primeFactors := [2,3,673]}])

theorem pr64763 : Nat.Prime 64763 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,32381]},
    .lucas {root := 2, primeFactors := [2,5,1619]},
    .lucas {root := 2, primeFactors := [2,809]}])

theorem pr64849 : Nat.Prime 64849 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,7,193]}])

theorem pr64853 : Nat.Prime 64853 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,31,523]}])

theorem pr64879 : Nat.Prime 64879 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,11,983]}])

theorem pr64921 : Nat.Prime 64921 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,541]}])

theorem pr64997 : Nat.Prime 64997 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,16249]},
    .lucas {root := 17, primeFactors := [2,3,677]}])

theorem pr65053 : Nat.Prime 65053 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,13,139]}])

theorem pr65071 : Nat.Prime 65071 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,241]}])

theorem pr65371 : Nat.Prime 65371 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,2179]},
    .lucas {root := 7, primeFactors := [2,3,11]}])

theorem pr65479 : Nat.Prime 65479 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,7,1559]},
    .lucas {root := 19, primeFactors := [2,19,41]}])

theorem pr65497 : Nat.Prime 65497 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,2729]},
    .lucas {root := 3, primeFactors := [2,11,31]}])

theorem pr65609 : Nat.Prime 65609 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,59,139]}])

theorem pr65881 : Nat.Prime 65881 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,5,61]}])

theorem pr66037 : Nat.Prime 66037 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5503]},
    .lucas {root := 3, primeFactors := [2,3,7,131]}])

theorem pr66343 : Nat.Prime 66343 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,11057]},
    .lucas {root := 3, primeFactors := [2,691]}])

theorem pr66853 : Nat.Prime 66853 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,619]}])

theorem pr67057 : Nat.Prime 67057 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,11,127]}])

theorem pr67079 : Nat.Prime 67079 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,11,3049]},
    .lucas {root := 11, primeFactors := [2,3,127]}])

theorem pr67141 : Nat.Prime 67141 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,373]}])

theorem pr67169 : Nat.Prime 67169 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,2099]},
    .lucas {root := 2, primeFactors := [2,1049]},
    .lucas {root := 3, primeFactors := [2,131]}])

theorem pr67187 : Nat.Prime 67187 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,4799]},
    .lucas {root := 7, primeFactors := [2,2399]},
    .lucas {root := 11, primeFactors := [2,11,109]}])

theorem pr67349 : Nat.Prime 67349 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,113,149]}])

theorem pr67391 : Nat.Prime 67391 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,5,23,293]}])

theorem pr67399 : Nat.Prime 67399 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,47,239]}])

theorem pr67651 : Nat.Prime 67651 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,5,11,41]}])

theorem pr67699 : Nat.Prime 67699 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,3761]},
    .lucas {root := 3, primeFactors := [2,5,47]}])

theorem pr67751 : Nat.Prime 67751 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,5,271]}])

theorem pr67777 : Nat.Prime 67777 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,353]}])

theorem pr67843 : Nat.Prime 67843 := by
  primality (cert := .witnesses [.lucas {root := 14, primeFactors := [2,3,3769]},
    .lucas {root := 7, primeFactors := [2,3,157]}])

theorem pr67939 : Nat.Prime 67939 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,13,67]}])

theorem pr68099 : Nat.Prime 68099 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,79,431]}])

theorem pr68449 : Nat.Prime 68449 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,23,31]}])

theorem pr68491 : Nat.Prime 68491 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,5,761]}])

theorem pr68507 : Nat.Prime 68507 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,34253]},
    .lucas {root := 2, primeFactors := [2,8563]},
    .lucas {root := 2, primeFactors := [2,3,1427]},
    .lucas {root := 2, primeFactors := [2,23,31]}])

theorem pr68567 : Nat.Prime 68567 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,34283]},
    .lucas {root := 2, primeFactors := [2,61,281]}])

theorem pr68669 : Nat.Prime 68669 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,17167]},
    .lucas {root := 3, primeFactors := [2,3,2861]},
    .lucas {root := 2, primeFactors := [2,5,11,13]}])

theorem pr69383 : Nat.Prime 69383 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,113,307]}])

theorem pr69481 : Nat.Prime 69481 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,5,193]}])

theorem pr69847 : Nat.Prime 69847 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,7,1663]},
    .lucas {root := 3, primeFactors := [2,3,277]}])

theorem pr69991 : Nat.Prime 69991 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,2333]},
    .lucas {root := 2, primeFactors := [2,11,53]}])

theorem pr70001 : Nat.Prime 70001 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,7]}])

theorem pr70123 : Nat.Prime 70123 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,13,29,31]}])

theorem pr70199 : Nat.Prime 70199 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,35099]},
    .lucas {root := 2, primeFactors := [2,7,23,109]}])

theorem pr70439 : Nat.Prime 70439 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,41,859]}])

theorem pr70621 : Nat.Prime 70621 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,5,11,107]}])

theorem pr71209 : Nat.Prime 71209 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,23,43]}])

theorem pr71527 : Nat.Prime 71527 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,13,131]}])

theorem pr71837 : Nat.Prime 71837 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,17959]},
    .lucas {root := 6, primeFactors := [2,3,41,73]}])

theorem pr72031 : Nat.Prime 72031 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,7]}])

theorem pr72089 : Nat.Prime 72089 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,9011]},
    .lucas {root := 2, primeFactors := [2,5,17,53]}])

theorem pr72173 : Nat.Prime 72173 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,18043]},
    .lucas {root := 2, primeFactors := [2,3,31,97]}])

theorem pr72287 : Nat.Prime 72287 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,47,769]}])

theorem pr72577 : Nat.Prime 72577 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,7]}])

theorem pr72673 : Nat.Prime 72673 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,757]}])

theorem pr72767 : Nat.Prime 72767 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,36383]},
    .lucas {root := 5, primeFactors := [2,18191]},
    .lucas {root := 29, primeFactors := [2,5,17,107]}])

theorem pr73277 : Nat.Prime 73277 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,2617]},
    .lucas {root := 5, primeFactors := [2,3,109]}])

theorem pr73309 : Nat.Prime 73309 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,41,149]}])

theorem pr73379 : Nat.Prime 73379 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,19,1931]},
    .lucas {root := 2, primeFactors := [2,5,193]}])

theorem pr73673 : Nat.Prime 73673 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,9209]},
    .lucas {root := 3, primeFactors := [2,1151]},
    .lucas {root := 17, primeFactors := [2,5,23]}])

theorem pr73819 : Nat.Prime 73819 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,1367]},
    .lucas {root := 5, primeFactors := [2,683]}])

theorem pr73859 : Nat.Prime 73859 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,36929]},
    .lucas {root := 3, primeFactors := [2,577]}])

theorem pr73897 : Nat.Prime 73897 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,3079]},
    .lucas {root := 6, primeFactors := [2,3,19]}])

theorem pr74077 : Nat.Prime 74077 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,6173]},
    .lucas {root := 2, primeFactors := [2,1543]},
    .lucas {root := 5, primeFactors := [2,3,257]}])

theorem pr74149 : Nat.Prime 74149 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,37,167]}])

theorem pr74509 : Nat.Prime 74509 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,887]}])

theorem pr74531 : Nat.Prime 74531 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,29,257]}])

theorem pr74587 : Nat.Prime 74587 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,31,401]}])

theorem pr74707 : Nat.Prime 74707 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,12451]},
    .lucas {root := 3, primeFactors := [2,3,5,83]}])

theorem pr74729 : Nat.Prime 74729 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,9341]},
    .lucas {root := 2, primeFactors := [2,5,467]}])

theorem pr75017 : Nat.Prime 75017 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,9377]},
    .lucas {root := 3, primeFactors := [2,293]}])

theorem pr75239 : Nat.Prime 75239 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,37619]},
    .lucas {root := 2, primeFactors := [2,7,2687]},
    .lucas {root := 5, primeFactors := [2,17,79]}])

theorem pr75773 : Nat.Prime 75773 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,19,997]}])

theorem pr75913 : Nat.Prime 75913 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,3163]},
    .lucas {root := 3, primeFactors := [2,3,17,31]}])

theorem pr76243 : Nat.Prime 76243 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,97,131]}])

theorem pr76541 : Nat.Prime 76541 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,5,43,89]}])

theorem pr76649 : Nat.Prime 76649 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,11,13,67]}])

theorem pr76697 : Nat.Prime 76697 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,9587]},
    .lucas {root := 2, primeFactors := [2,4793]},
    .lucas {root := 3, primeFactors := [2,599]}])

theorem pr77417 : Nat.Prime 77417 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,9677]},
    .lucas {root := 2, primeFactors := [2,41,59]}])

theorem pr77447 : Nat.Prime 77447 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,38723]},
    .lucas {root := 2, primeFactors := [2,19,1019]}])

theorem pr77527 : Nat.Prime 77527 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,59,73]}])

theorem pr78317 : Nat.Prime 78317 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,2797]},
    .lucas {root := 2, primeFactors := [2,3,233]}])

theorem pr78467 : Nat.Prime 78467 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,39233]},
    .lucas {root := 3, primeFactors := [2,613]}])

theorem pr78539 : Nat.Prime 78539 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,107,367]}])

theorem pr78697 : Nat.Prime 78697 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,1093]},
    .lucas {root := 5, primeFactors := [2,3,7,13]}])

theorem pr78853 : Nat.Prime 78853 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,6571]},
    .lucas {root := 3, primeFactors := [2,3,5,73]}])

theorem pr78877 : Nat.Prime 78877 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,313]}])

theorem pr79861 : Nat.Prime 79861 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,11]}])

theorem pr80177 : Nat.Prime 80177 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5011]},
    .lucas {root := 2, primeFactors := [2,3,5,167]}])

theorem pr80341 : Nat.Prime 80341 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,13,103]}])

theorem pr80407 : Nat.Prime 80407 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,1489]},
    .lucas {root := 14, primeFactors := [2,3,31]}])

theorem pr80671 : Nat.Prime 80671 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,5,2689]},
    .lucas {root := 19, primeFactors := [2,3,7]}])

theorem pr80687 : Nat.Prime 80687 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,40343]},
    .lucas {root := 5, primeFactors := [2,23,877]}])

theorem pr80737 : Nat.Prime 80737 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,29]}])

theorem pr81013 : Nat.Prime 81013 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,43,157]}])

theorem pr81019 : Nat.Prime 81019 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,643]}])

theorem pr81097 : Nat.Prime 81097 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,31,109]}])

theorem pr81119 : Nat.Prime 81119 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,40559]},
    .lucas {root := 7, primeFactors := [2,7,2897]},
    .lucas {root := 3, primeFactors := [2,181]}])

theorem pr81299 : Nat.Prime 81299 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,5807]},
    .lucas {root := 5, primeFactors := [2,2903]},
    .lucas {root := 5, primeFactors := [2,1451]},
    .lucas {root := 2, primeFactors := [2,5,29]}])

theorem pr81353 : Nat.Prime 81353 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,10169]},
    .lucas {root := 3, primeFactors := [2,31,41]}])

theorem pr81551 : Nat.Prime 81551 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,5,7,233]}])

theorem pr81869 : Nat.Prime 81869 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,97,211]}])

theorem pr81943 : Nat.Prime 81943 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,7,1951]},
    .lucas {root := 3, primeFactors := [2,3,5,13]}])

theorem pr82021 : Nat.Prime 82021 := by
  primality (cert := .witnesses [.lucas {root := 22, primeFactors := [2,3,5,1367]},
    .lucas {root := 5, primeFactors := [2,683]}])

theorem pr82349 : Nat.Prime 82349 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,17,173]}])

theorem pr82651 : Nat.Prime 82651 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5,19,29]}])

theorem pr82847 : Nat.Prime 82847 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,23,1801]},
    .lucas {root := 11, primeFactors := [2,3,5]}])

theorem pr83177 : Nat.Prime 83177 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,37,281]}])

theorem pr83231 : Nat.Prime 83231 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,5,7,29,41]}])

theorem pr83299 : Nat.Prime 83299 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,13883]},
    .lucas {root := 2, primeFactors := [2,11,631]}])

theorem pr83773 : Nat.Prime 83773 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,13,179]}])

theorem pr83869 : Nat.Prime 83869 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,29,241]}])

theorem pr83903 : Nat.Prime 83903 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,7,13,461]}])

theorem pr83987 : Nat.Prime 83987 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,857]}])

theorem pr84443 : Nat.Prime 84443 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,42221]},
    .lucas {root := 2, primeFactors := [2,5,2111]},
    .lucas {root := 7, primeFactors := [2,5,211]}])

theorem pr84463 : Nat.Prime 84463 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,7,2011]},
    .lucas {root := 3, primeFactors := [2,3,5,67]}])

theorem pr84467 : Nat.Prime 84467 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,157,269]}])

theorem pr84559 : Nat.Prime 84559 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,17,829]}])

theorem pr84713 : Nat.Prime 84713 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,10589]},
    .lucas {root := 2, primeFactors := [2,2647]},
    .lucas {root := 3, primeFactors := [2,3,7]}])

theorem pr84809 : Nat.Prime 84809 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,10601]},
    .lucas {root := 3, primeFactors := [2,5,53]}])

theorem pr84947 : Nat.Prime 84947 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,42473]},
    .lucas {root := 3, primeFactors := [2,5309]},
    .lucas {root := 2, primeFactors := [2,1327]},
    .lucas {root := 3, primeFactors := [2,3,13,17]}])

theorem pr85147 : Nat.Prime 85147 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,23,617]}])

theorem pr85523 : Nat.Prime 85523 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,61,701]}])

theorem pr85639 : Nat.Prime 85639 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,2039]},
    .lucas {root := 7, primeFactors := [2,1019]}])

theorem pr86249 : Nat.Prime 86249 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,10781]},
    .lucas {root := 10, primeFactors := [2,5,7,11]}])

theorem pr86579 : Nat.Prime 86579 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,73,593]}])

theorem pr86629 : Nat.Prime 86629 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7219]},
    .lucas {root := 2, primeFactors := [2,3,401]}])

theorem pr86837 : Nat.Prime 86837 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,17,1277]},
    .lucas {root := 2, primeFactors := [2,11,29]}])

theorem pr86857 : Nat.Prime 86857 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,7,11,47]}])

theorem pr87293 : Nat.Prime 87293 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,139,157]}])

theorem pr87473 : Nat.Prime 87473 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,7,11,71]}])

theorem pr87881 : Nat.Prime 87881 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5,13]}])

theorem pr88069 : Nat.Prime 88069 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,41,179]}])

theorem pr88177 : Nat.Prime 88177 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,11,167]}])

end DC1429
