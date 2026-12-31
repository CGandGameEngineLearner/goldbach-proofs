import Mathlib
namespace DC1429

theorem pr42036440737 : Nat.Prime 42036440737 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,17,3571,7213]},
    .lucas {root := 2, primeFactors := [2,3,5,7,17]},
    .lucas {root := 5, primeFactors := [2,3,601]}])

theorem pr42036834767 : Nat.Prime 42036834767 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,5381,3906043]},
    .lucas {root := 3, primeFactors := [2,5,269]},
    .lucas {root := 2, primeFactors := [2,3,7,93001]},
    .lucas {root := 14, primeFactors := [2,3,5,31]}])

theorem pr42038261207 : Nat.Prime 42038261207 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,29,71,227,44971]},
    .lucas {root := 3, primeFactors := [2,3,5,1499]},
    .lucas {root := 2, primeFactors := [2,7,107]}])

theorem pr42042504289 : Nat.Prime 42042504289 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,67,173,37783]},
    .lucas {root := 3, primeFactors := [2,3,2099]},
    .lucas {root := 2, primeFactors := [2,1049]},
    .lucas {root := 3, primeFactors := [2,131]}])

theorem pr42042761287 : Nat.Prime 42042761287 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,31,226036351]},
    .lucas {root := 14, primeFactors := [2,3,5,19,26437]},
    .lucas {root := 5, primeFactors := [2,3,2203]},
    .lucas {root := 5, primeFactors := [2,3,367]}])

theorem pr42042796889 : Nat.Prime 42042796889 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5255349611]},
    .lucas {root := 2, primeFactors := [2,5,7,401,187223]},
    .lucas {root := 5, primeFactors := [2,7,43,311]}])

theorem pr42043075447 : Nat.Prime 42043075447 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,23,304659967]},
    .lucas {root := 3, primeFactors := [2,3,13,83,47059]},
    .lucas {root := 2, primeFactors := [2,3,11,23,31]}])

theorem pr42044636237 : Nat.Prime 42044636237 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,293,1481,24223]},
    .lucas {root := 3, primeFactors := [2,5,37]},
    .lucas {root := 3, primeFactors := [2,3,11,367]}])

theorem pr42044664947 : Nat.Prime 42044664947 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,4993,4210361]},
    .lucas {root := 5, primeFactors := [2,3,13]},
    .lucas {root := 6, primeFactors := [2,5,7,11,1367]},
    .lucas {root := 5, primeFactors := [2,683]}])

theorem pr42045816139 : Nat.Prime 42045816139 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7007636023]},
    .lucas {root := 5, primeFactors := [2,3,73,15999169]},
    .lucas {root := 41, primeFactors := [2,3,23,3623]},
    .lucas {root := 5, primeFactors := [2,1811]},
    .lucas {root := 6, primeFactors := [2,5,181]}])

theorem pr42046515677 : Nat.Prime 42046515677 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,2179,438551]},
    .lucas {root := 7, primeFactors := [2,3,11]},
    .lucas {root := 11, primeFactors := [2,5,7,179]}])

theorem pr42054302887 : Nat.Prime 42054302887 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,2477,2829653]},
    .lucas {root := 2, primeFactors := [2,619]},
    .lucas {root := 2, primeFactors := [2,7,14437]},
    .lucas {root := 5, primeFactors := [2,3,401]}])

theorem pr42055889537 : Nat.Prime 42055889537 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,1999,164363]},
    .lucas {root := 3, primeFactors := [2,3,37]},
    .lucas {root := 2, primeFactors := [2,11,31,241]}])

theorem pr42059367817 : Nat.Prime 42059367817 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,1752473659]},
    .lucas {root := 14, primeFactors := [2,3,13,2539,8849]},
    .lucas {root := 2, primeFactors := [2,3,47]},
    .lucas {root := 3, primeFactors := [2,7,79]}])

theorem pr42060667807 : Nat.Prime 42060667807 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,2336703767]},
    .lucas {root := 5, primeFactors := [2,709,1647887]},
    .lucas {root := 5, primeFactors := [2,541,1523]},
    .lucas {root := 2, primeFactors := [2,761]}])

theorem pr42061353577 : Nat.Prime 42061353577 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,11,2309,69001]},
    .lucas {root := 2, primeFactors := [2,577]},
    .lucas {root := 19, primeFactors := [2,3,5,23]}])

theorem pr42061404379 : Nat.Prime 42061404379 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,1001462009]},
    .lucas {root := 3, primeFactors := [2,1901,65851]},
    .lucas {root := 2, primeFactors := [2,5,19]},
    .lucas {root := 3, primeFactors := [2,3,5,439]}])

theorem pr42065911837 : Nat.Prime 42065911837 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,13,29,3099463]},
    .lucas {root := 3, primeFactors := [2,3,29,47,379]}])

theorem pr42070182389 : Nat.Prime 42070182389 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,13,809041969]},
    .lucas {root := 11, primeFactors := [2,3,7,17,31,1523]},
    .lucas {root := 2, primeFactors := [2,761]}])

theorem pr42072644839 : Nat.Prime 42072644839 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,7,1001729639]},
    .lucas {root := 7, primeFactors := [2,7,13,37,79,269]}])

theorem pr42073129939 : Nat.Prime 42073129939 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,1001741189]},
    .lucas {root := 2, primeFactors := [2,7,1303,27457]},
    .lucas {root := 6, primeFactors := [2,3,7,31]},
    .lucas {root := 7, primeFactors := [2,3,11,13]}])

theorem pr42074132237 : Nat.Prime 42074132237 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,47527,221317]},
    .lucas {root := 3, primeFactors := [2,3,89]},
    .lucas {root := 5, primeFactors := [2,3,18443]},
    .lucas {root := 2, primeFactors := [2,9221]},
    .lucas {root := 2, primeFactors := [2,5,461]}])

theorem pr42074754419 : Nat.Prime 42074754419 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,17,1237492777]},
    .lucas {root := 5, primeFactors := [2,3,13,3966323]},
    .lucas {root := 2, primeFactors := [2,653,3037]},
    .lucas {root := 2, primeFactors := [2,3,11,23]}])

theorem pr42075833447 : Nat.Prime 42075833447 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,21037916723]},
    .lucas {root := 2, primeFactors := [2,443,23744827]},
    .lucas {root := 2, primeFactors := [2,3,7,20939]},
    .lucas {root := 2, primeFactors := [2,19,29]}])

theorem pr42085303457 : Nat.Prime 42085303457 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,7,41,617,1061]},
    .lucas {root := 2, primeFactors := [2,5,53]}])

theorem pr42087322967 : Nat.Prime 42087322967 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,13,167,745621]},
    .lucas {root := 23, primeFactors := [2,3,5,17,43]}])

theorem pr42088075229 : Nat.Prime 42088075229 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,233,991,45569]},
    .lucas {root := 3, primeFactors := [2,89]}])

theorem pr42090426149 : Nat.Prime 42090426149 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,10522606537]},
    .lucas {root := 5, primeFactors := [2,3,13,23,83,151]}])

theorem pr42092466257 : Nat.Prime 42092466257 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,4783,550027]},
    .lucas {root := 6, primeFactors := [2,3,797]},
    .lucas {root := 3, primeFactors := [2,3,30557]},
    .lucas {root := 2, primeFactors := [2,7639]},
    .lucas {root := 7, primeFactors := [2,3,19,67]}])

theorem pr42094841419 : Nat.Prime 42094841419 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,8923,37441]},
    .lucas {root := 2, primeFactors := [2,3,1487]},
    .lucas {root := 5, primeFactors := [2,743]},
    .lucas {root := 17, primeFactors := [2,3,5,13]}])

theorem pr42095137177 : Nat.Prime 42095137177 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,61,71,2213]},
    .lucas {root := 2, primeFactors := [2,7,79]}])

theorem pr42099553189 : Nat.Prime 42099553189 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,11,23,151,4373]},
    .lucas {root := 2, primeFactors := [2,1093]},
    .lucas {root := 5, primeFactors := [2,3,7,13]}])

theorem pr42101370547 : Nat.Prime 42101370547 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,53,977,135511]},
    .lucas {root := 3, primeFactors := [2,3,5,4517]},
    .lucas {root := 2, primeFactors := [2,1129]},
    .lucas {root := 11, primeFactors := [2,3,47]}])

theorem pr42105923749 : Nat.Prime 42105923749 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,17,73,134639]},
    .lucas {root := 13, primeFactors := [2,7,59,163]}])

theorem pr42110464489 : Nat.Prime 42110464489 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,661,2654467]},
    .lucas {root := 22, primeFactors := [2,3,47,9413]},
    .lucas {root := 3, primeFactors := [2,13,181]}])

theorem pr42112827979 : Nat.Prime 42112827979 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,13,29,599,31081]},
    .lucas {root := 13, primeFactors := [2,3,5,7,37]}])

theorem pr42112926059 : Nat.Prime 42112926059 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,41,131,283,1979]},
    .lucas {root := 2, primeFactors := [2,23,43]}])

theorem pr42115278347 : Nat.Prime 42115278347 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,31,139,4886897]},
    .lucas {root := 3, primeFactors := [2,7,43633]},
    .lucas {root := 5, primeFactors := [2,3,101]}])

theorem pr42115959359 : Nat.Prime 42115959359 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,11,17,193,583469]},
    .lucas {root := 2, primeFactors := [2,199,733]}])

theorem pr42116030797 : Nat.Prime 42116030797 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,7,29,2789,6199]},
    .lucas {root := 2, primeFactors := [2,17,41]},
    .lucas {root := 3, primeFactors := [2,3,1033]},
    .lucas {root := 5, primeFactors := [2,3,43]}])

theorem pr42116475559 : Nat.Prime 42116475559 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,7019412593]},
    .lucas {root := 3, primeFactors := [2,19,197,117209]},
    .lucas {root := 3, primeFactors := [2,7,13,23]}])

theorem pr42124447507 : Nat.Prime 42124447507 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7020741251]},
    .lucas {root := 2, primeFactors := [2,5,5616593]},
    .lucas {root := 3, primeFactors := [2,351037]},
    .lucas {root := 5, primeFactors := [2,3,7,199]}])

theorem pr42126106549 : Nat.Prime 42126106549 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,9187,382117]},
    .lucas {root := 3, primeFactors := [2,3,1531]},
    .lucas {root := 2, primeFactors := [2,3,5,17]},
    .lucas {root := 2, primeFactors := [2,3,7,4549]},
    .lucas {root := 6, primeFactors := [2,3,379]}])

theorem pr42128821187 : Nat.Prime 42128821187 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,21064410593]},
    .lucas {root := 3, primeFactors := [2,17,41,953,991]}])

theorem pr42131214179 : Nat.Prime 42131214179 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11329,1859441]},
    .lucas {root := 7, primeFactors := [2,3,59]},
    .lucas {root := 3, primeFactors := [2,5,11,2113]},
    .lucas {root := 5, primeFactors := [2,3,11]}])

theorem pr42132438947 : Nat.Prime 42132438947 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13,113,14340517]},
    .lucas {root := 2, primeFactors := [2,3,19,62897]},
    .lucas {root := 3, primeFactors := [2,3931]},
    .lucas {root := 2, primeFactors := [2,3,5,131]}])

theorem pr42138955447 : Nat.Prime 42138955447 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,7,1003308463]},
    .lucas {root := 11, primeFactors := [2,3,13,4287643]},
    .lucas {root := 2, primeFactors := [2,3,599,1193]},
    .lucas {root := 3, primeFactors := [2,149]}])

theorem pr42141201709 : Nat.Prime 42141201709 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,41,85652849]},
    .lucas {root := 3, primeFactors := [2,101,53003]},
    .lucas {root := 2, primeFactors := [2,26501]},
    .lucas {root := 2, primeFactors := [2,5,53]}])

theorem pr42142423159 : Nat.Prime 42142423159 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,11,7069,30109]},
    .lucas {root := 2, primeFactors := [2,3,19,31]},
    .lucas {root := 2, primeFactors := [2,3,13,193]}])

theorem pr42145134497 : Nat.Prime 42145134497 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,23,113,313,1619]},
    .lucas {root := 2, primeFactors := [2,809]}])

theorem pr42146589689 : Nat.Prime 42146589689 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,151,293,17011]},
    .lucas {root := 2, primeFactors := [2,3,5,7]}])

theorem pr42150398747 : Nat.Prime 42150398747 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,41,1523,337511]},
    .lucas {root := 2, primeFactors := [2,761]},
    .lucas {root := 11, primeFactors := [2,5,33751]},
    .lucas {root := 6, primeFactors := [2,3,5]}])

theorem pr42151472269 : Nat.Prime 42151472269 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,71,49473559]},
    .lucas {root := 7, primeFactors := [2,3,916177]},
    .lucas {root := 5, primeFactors := [2,3,19087]},
    .lucas {root := 19, primeFactors := [2,3,3181]},
    .lucas {root := 7, primeFactors := [2,3,5,53]}])

theorem pr42151640567 : Nat.Prime 42151640567 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,7,3010831469]},
    .lucas {root := 2, primeFactors := [2,23,47,181,3847]},
    .lucas {root := 5, primeFactors := [2,3,641]}])

theorem pr42152435089 : Nat.Prime 42152435089 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,571,1537961]},
    .lucas {root := 3, primeFactors := [2,5,38449]},
    .lucas {root := 13, primeFactors := [2,3,89]}])

theorem pr42152875769 : Nat.Prime 42152875769 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5269109471]},
    .lucas {root := 13, primeFactors := [2,5,29,2731,6653]},
    .lucas {root := 3, primeFactors := [2,3,5,7,13]},
    .lucas {root := 2, primeFactors := [2,1663]},
    .lucas {root := 3, primeFactors := [2,3,277]}])

theorem pr42154482169 : Nat.Prime 42154482169 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,769,761351]},
    .lucas {root := 13, primeFactors := [2,5,15227]},
    .lucas {root := 2, primeFactors := [2,23,331]}])

theorem pr42158687009 : Nat.Prime 42158687009 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,1317458969]},
    .lucas {root := 3, primeFactors := [2,7,61,227,1699]},
    .lucas {root := 3, primeFactors := [2,3,283]}])

theorem pr42162538189 : Nat.Prime 42162538189 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,4871,721319]},
    .lucas {root := 11, primeFactors := [2,5,487]},
    .lucas {root := 7, primeFactors := [2,13,27743]},
    .lucas {root := 5, primeFactors := [2,11,13,97]}])

theorem pr42163222589 : Nat.Prime 42163222589 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,17,1319,470089]},
    .lucas {root := 13, primeFactors := [2,659]},
    .lucas {root := 17, primeFactors := [2,3,6529]},
    .lucas {root := 7, primeFactors := [2,3,17]}])

theorem pr42163922747 : Nat.Prime 42163922747 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,1916541943]},
    .lucas {root := 3, primeFactors := [2,3,7,3463,13177]},
    .lucas {root := 3, primeFactors := [2,3,577]},
    .lucas {root := 5, primeFactors := [2,3,61]}])

theorem pr42165365587 : Nat.Prime 42165365587 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,47,229,652937]},
    .lucas {root := 3, primeFactors := [2,17,4801]},
    .lucas {root := 7, primeFactors := [2,3,5]}])

theorem pr42170480497 : Nat.Prime 42170480497 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,23,191,823]}])

theorem pr42173536697 : Nat.Prime 42173536697 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5271692087]},
    .lucas {root := 5, primeFactors := [2,7417,355379]},
    .lucas {root := 5, primeFactors := [2,3,103]},
    .lucas {root := 2, primeFactors := [2,137,1297]},
    .lucas {root := 10, primeFactors := [2,3]}])

theorem pr42175779557 : Nat.Prime 42175779557 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,1847,5708687]},
    .lucas {root := 5, primeFactors := [2,13,71]},
    .lucas {root := 5, primeFactors := [2,2854343]},
    .lucas {root := 5, primeFactors := [2,71,20101]},
    .lucas {root := 6, primeFactors := [2,3,5,67]}])

theorem pr42178310129 : Nat.Prime 42178310129 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,2636144383]},
    .lucas {root := 3, primeFactors := [2,3,439357397]},
    .lucas {root := 2, primeFactors := [2,1951,56299]},
    .lucas {root := 3, primeFactors := [2,3,5,13]},
    .lucas {root := 10, primeFactors := [2,3,11,853]}])

theorem pr42181965677 : Nat.Prime 42181965677 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,27773,379703]},
    .lucas {root := 2, primeFactors := [2,53,131]},
    .lucas {root := 5, primeFactors := [2,189851]},
    .lucas {root := 2, primeFactors := [2,5,3797]},
    .lucas {root := 2, primeFactors := [2,13,73]}])

theorem pr42191738089 : Nat.Prime 42191738089 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,277,367,17293]},
    .lucas {root := 7, primeFactors := [2,3,11,131]}])

theorem pr42194311139 : Nat.Prime 42194311139 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,42239,71353]},
    .lucas {root := 7, primeFactors := [2,7,431]},
    .lucas {root := 5, primeFactors := [2,3,991]}])

theorem pr42199708027 : Nat.Prime 42199708027 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,1004754953]},
    .lucas {root := 3, primeFactors := [2,125594369]},
    .lucas {root := 3, primeFactors := [2,17,28859]},
    .lucas {root := 2, primeFactors := [2,47,307]}])

theorem pr42201140479 : Nat.Prime 42201140479 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,7,647,1552997]},
    .lucas {root := 2, primeFactors := [2,199,1951]},
    .lucas {root := 3, primeFactors := [2,3,5,13]}])

theorem pr42201503437 : Nat.Prime 42201503437 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,2389,1472077]},
    .lucas {root := 2, primeFactors := [2,3,199]},
    .lucas {root := 6, primeFactors := [2,3,103,397]}])

theorem pr42201783409 : Nat.Prime 42201783409 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,3,379,1367,1697]},
    .lucas {root := 5, primeFactors := [2,683]},
    .lucas {root := 3, primeFactors := [2,53]}])

theorem pr42206315929 : Nat.Prime 42206315929 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,7,2683,93637]},
    .lucas {root := 2, primeFactors := [2,3,149]},
    .lucas {root := 5, primeFactors := [2,3,17]}])

theorem pr42206925749 : Nat.Prime 42206925749 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13,16411,49459]},
    .lucas {root := 3, primeFactors := [2,3,5,547]},
    .lucas {root := 3, primeFactors := [2,3,8243]},
    .lucas {root := 2, primeFactors := [2,13,317]}])

theorem pr42209311267 : Nat.Prime 42209311267 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,31,809,93503]},
    .lucas {root := 5, primeFactors := [2,46751]},
    .lucas {root := 11, primeFactors := [2,5,11,17]}])

theorem pr42211056497 : Nat.Prime 42211056497 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,1973,191021]},
    .lucas {root := 2, primeFactors := [2,17,29]},
    .lucas {root := 2, primeFactors := [2,5,9551]},
    .lucas {root := 11, primeFactors := [2,5,191]}])

theorem pr42212315419 : Nat.Prime 42212315419 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,13,77311933]},
    .lucas {root := 2, primeFactors := [2,3,6442661]},
    .lucas {root := 3, primeFactors := [2,5,7,17,2707]},
    .lucas {root := 2, primeFactors := [2,3,11,41]}])

theorem pr42217363427 : Nat.Prime 42217363427 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,2269,1329011]},
    .lucas {root := 2, primeFactors := [2,3,7]},
    .lucas {root := 6, primeFactors := [2,5,347,383]}])

theorem pr42218055497 : Nat.Prime 42218055497 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,39209,134593]},
    .lucas {root := 3, primeFactors := [2,13,29]},
    .lucas {root := 10, primeFactors := [2,3,701]}])

theorem pr42221505229 : Nat.Prime 42221505229 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,463,155087]},
    .lucas {root := 5, primeFactors := [2,77543]},
    .lucas {root := 5, primeFactors := [2,137,283]}])

theorem pr42224536127 : Nat.Prime 42224536127 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,719,29363377]},
    .lucas {root := 5, primeFactors := [2,3,7,281,311]}])

theorem pr42225298439 : Nat.Prime 42225298439 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,151,179,781111]},
    .lucas {root := 3, primeFactors := [2,3,5,11,263]}])

theorem pr42227954617 : Nat.Prime 42227954617 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,293,6005113]},
    .lucas {root := 5, primeFactors := [2,3,53,4721]},
    .lucas {root := 6, primeFactors := [2,5,59]}])

theorem pr42230258417 : Nat.Prime 42230258417 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,17,23,523,12907]},
    .lucas {root := 2, primeFactors := [2,3,239]}])

theorem pr42232107187 : Nat.Prime 42232107187 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,61,67,3137]},
    .lucas {root := 3, primeFactors := [2,7]}])

theorem pr42237525857 : Nat.Prime 42237525857 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,1319922683]},
    .lucas {root := 2, primeFactors := [2,13,37,107,12823]},
    .lucas {root := 3, primeFactors := [2,3,2137]},
    .lucas {root := 10, primeFactors := [2,3,89]}])

theorem pr42241560289 : Nat.Prime 42241560289 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,17,4787,5407]},
    .lucas {root := 2, primeFactors := [2,2393]},
    .lucas {root := 3, primeFactors := [2,13,23]},
    .lucas {root := 3, primeFactors := [2,3,17,53]}])

theorem pr42242648029 : Nat.Prime 42242648029 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,7,67,7505801]},
    .lucas {root := 3, primeFactors := [2,5,37529]},
    .lucas {root := 3, primeFactors := [2,4691]},
    .lucas {root := 2, primeFactors := [2,5,7,67]}])

theorem pr42242976577 : Nat.Prime 42242976577 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,73,541,619]}])

theorem pr42244681117 : Nat.Prime 42244681117 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,11,41,61,11633]},
    .lucas {root := 3, primeFactors := [2,727]}])

theorem pr42244818947 : Nat.Prime 42244818947 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,1920219043]},
    .lucas {root := 2, primeFactors := [2,3,7,353,129517]},
    .lucas {root := 2, primeFactors := [2,3,43,251]}])

theorem pr42248309689 : Nat.Prime 42248309689 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,13,1459,30937]},
    .lucas {root := 3, primeFactors := [2,3]},
    .lucas {root := 15, primeFactors := [2,3,1289]},
    .lucas {root := 6, primeFactors := [2,7,23]}])

theorem pr42248920117 : Nat.Prime 42248920117 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,13,7853,34487]},
    .lucas {root := 2, primeFactors := [2,13,151]},
    .lucas {root := 5, primeFactors := [2,43,401]}])

theorem pr42250766339 : Nat.Prime 42250766339 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,1920489379]},
    .lucas {root := 2, primeFactors := [2,3,1097,291779]},
    .lucas {root := 3, primeFactors := [2,137]},
    .lucas {root := 2, primeFactors := [2,23,6343]},
    .lucas {root := 3, primeFactors := [2,3,7,151]}])

theorem pr42257045219 : Nat.Prime 42257045219 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,21128522609]},
    .lucas {root := 3, primeFactors := [2,1320532663]},
    .lucas {root := 5, primeFactors := [2,3,131,881,1907]},
    .lucas {root := 2, primeFactors := [2,953]}])

theorem pr42257385959 : Nat.Prime 42257385959 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,43,7867,62459]},
    .lucas {root := 3, primeFactors := [2,3,19,23]},
    .lucas {root := 6, primeFactors := [2,11,17,167]}])

theorem pr42261559289 : Nat.Prime 42261559289 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,13,379,659,1627]},
    .lucas {root := 3, primeFactors := [2,3,271]}])

theorem pr42264087517 : Nat.Prime 42264087517 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,167714633]},
    .lucas {root := 3, primeFactors := [2,593,35353]},
    .lucas {root := 5, primeFactors := [2,3,491]}])

theorem pr42264370747 : Nat.Prime 42264370747 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,13,13893613]},
    .lucas {root := 2, primeFactors := [2,3,89,13009]},
    .lucas {root := 7, primeFactors := [2,3,271]}])

theorem pr42265478039 : Nat.Prime 42265478039 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,7,41,8563,8599]},
    .lucas {root := 2, primeFactors := [2,3,1427]},
    .lucas {root := 2, primeFactors := [2,23,31]},
    .lucas {root := 3, primeFactors := [2,3,1433]},
    .lucas {root := 3, primeFactors := [2,179]}])

theorem pr42268081517 : Nat.Prime 42268081517 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,53,199377743]},
    .lucas {root := 5, primeFactors := [2,1163,85717]},
    .lucas {root := 5, primeFactors := [2,7,83]},
    .lucas {root := 2, primeFactors := [2,3,2381]},
    .lucas {root := 3, primeFactors := [2,5,7,17]}])

theorem pr42268861447 : Nat.Prime 42268861447 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,7,257,3915959]},
    .lucas {root := 11, primeFactors := [2,53,36943]},
    .lucas {root := 3, primeFactors := [2,3,47,131]}])

theorem pr42270984947 : Nat.Prime 42270984947 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,21135492473]},
    .lucas {root := 3, primeFactors := [2,3541,746099]},
    .lucas {root := 7, primeFactors := [2,3,5,59]},
    .lucas {root := 2, primeFactors := [2,373049]},
    .lucas {root := 3, primeFactors := [2,13,17,211]}])

theorem pr42272399747 : Nat.Prime 42272399747 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,2917,7245869]},
    .lucas {root := 5, primeFactors := [2,3]},
    .lucas {root := 2, primeFactors := [2,7,251,1031]},
    .lucas {root := 14, primeFactors := [2,5,103]}])

theorem pr42274843349 : Nat.Prime 42274843349 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,10568710837]},
    .lucas {root := 2, primeFactors := [2,3,31,47,201493]},
    .lucas {root := 2, primeFactors := [2,3,29,193]}])

theorem pr42275303267 : Nat.Prime 42275303267 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,593,5092183]},
    .lucas {root := 3, primeFactors := [2,3,79,3581]},
    .lucas {root := 2, primeFactors := [2,5,179]}])

theorem pr42283656139 : Nat.Prime 42283656139 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,21859,322397]},
    .lucas {root := 2, primeFactors := [2,3,3643]},
    .lucas {root := 2, primeFactors := [2,3,607]},
    .lucas {root := 2, primeFactors := [2,80599]},
    .lucas {root := 3, primeFactors := [2,3,7,19,101]}])

theorem pr42287028247 : Nat.Prime 42287028247 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,167,14067541]},
    .lucas {root := 6, primeFactors := [2,3,5,109,239]}])

theorem pr42287853119 : Nat.Prime 42287853119 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,7,3020560937]},
    .lucas {root := 3, primeFactors := [2,377570117]},
    .lucas {root := 2, primeFactors := [2,7,11,23,53299]},
    .lucas {root := 2, primeFactors := [2,3,7,47]}])

theorem pr42288114607 : Nat.Prime 42288114607 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,1439,4897859]},
    .lucas {root := 7, primeFactors := [2,719]},
    .lucas {root := 2, primeFactors := [2,7,19,18413]},
    .lucas {root := 2, primeFactors := [2,4603]},
    .lucas {root := 2, primeFactors := [2,3,13,59]}])

theorem pr42288828937 : Nat.Prime 42288828937 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,1762034539]},
    .lucas {root := 3, primeFactors := [2,3,11,113,236261]},
    .lucas {root := 2, primeFactors := [2,5,11813]},
    .lucas {root := 2, primeFactors := [2,2953]},
    .lucas {root := 13, primeFactors := [2,3,41]}])

theorem pr42289820827 : Nat.Prime 42289820827 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,11,23,113,246539]},
    .lucas {root := 2, primeFactors := [2,123269]},
    .lucas {root := 2, primeFactors := [2,30817]},
    .lucas {root := 5, primeFactors := [2,3,107]}])

theorem pr42293948027 : Nat.Prime 42293948027 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,4871,394673]},
    .lucas {root := 11, primeFactors := [2,5,487]},
    .lucas {root := 3, primeFactors := [2,17,1451]},
    .lucas {root := 2, primeFactors := [2,5,29]}])

theorem pr42296963437 : Nat.Prime 42296963437 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,7,13,12911161]},
    .lucas {root := 19, primeFactors := [2,3,5,17,6329]},
    .lucas {root := 3, primeFactors := [2,7,113]}])

theorem pr42302619287 : Nat.Prime 42302619287 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,112601,187843]},
    .lucas {root := 3, primeFactors := [2,5,563]},
    .lucas {root := 2, primeFactors := [2,3,31307]},
    .lucas {root := 2, primeFactors := [2,11,1423]},
    .lucas {root := 3, primeFactors := [2,3,79]}])

theorem pr42303880337 : Nat.Prime 42303880337 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,463,5710567]},
    .lucas {root := 3, primeFactors := [2,3,83,11467]},
    .lucas {root := 5, primeFactors := [2,3,7,13]}])

theorem pr42306197119 : Nat.Prime 42306197119 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7051032853]},
    .lucas {root := 5, primeFactors := [2,3,23189,25339]},
    .lucas {root := 2, primeFactors := [2,11,17,31]},
    .lucas {root := 3, primeFactors := [2,3,41,103]}])

theorem pr42308023847 : Nat.Prime 42308023847 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,11,29,433,5281]},
    .lucas {root := 7, primeFactors := [2,3,5,11]}])

theorem pr42308600447 : Nat.Prime 42308600447 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,7,8689,347801]},
    .lucas {root := 13, primeFactors := [2,3,181]},
    .lucas {root := 3, primeFactors := [2,5,37,47]}])

theorem pr42309879127 : Nat.Prime 42309879127 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,23,757,405011]},
    .lucas {root := 2, primeFactors := [2,5,101,401]}])

theorem pr42311497009 : Nat.Prime 42311497009 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,11,80135411]},
    .lucas {root := 2, primeFactors := [2,5,29,137,2017]},
    .lucas {root := 5, primeFactors := [2,3,7]}])

theorem pr42314271949 : Nat.Prime 42314271949 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,13,43,181,11617]},
    .lucas {root := 10, primeFactors := [2,3,11]}])

theorem pr42314432549 : Nat.Prime 42314432549 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,59,179298443]},
    .lucas {root := 2, primeFactors := [2,5821,15401]},
    .lucas {root := 6, primeFactors := [2,3,5,97]},
    .lucas {root := 6, primeFactors := [2,5,7,11]}])

theorem pr42316608247 : Nat.Prime 42316608247 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,11,197,3254623]},
    .lucas {root := 3, primeFactors := [2,3,7,77491]},
    .lucas {root := 3, primeFactors := [2,3,5,7,41]}])

theorem pr42318375439 : Nat.Prime 42318375439 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,43,11923,13757]},
    .lucas {root := 5, primeFactors := [2,3,1987]},
    .lucas {root := 2, primeFactors := [2,3,331]},
    .lucas {root := 2, primeFactors := [2,19,181]}])

theorem pr42320459087 : Nat.Prime 42320459087 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,21160229543]},
    .lucas {root := 5, primeFactors := [2,53,71,2811617]},
    .lucas {root := 3, primeFactors := [2,41,2143]},
    .lucas {root := 3, primeFactors := [2,3,7,17]}])

theorem pr42323085569 : Nat.Prime 42323085569 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,165324553]},
    .lucas {root := 10, primeFactors := [2,3,23,299501]},
    .lucas {root := 3, primeFactors := [2,5,599]}])

theorem pr42326371049 : Nat.Prime 42326371049 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,13,31,419,31333]},
    .lucas {root := 5, primeFactors := [2,3,7,373]}])

theorem pr42332402659 : Nat.Prime 42332402659 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,7,13,23,3370951]},
    .lucas {root := 6, primeFactors := [2,3,5,11,227]}])

theorem pr42334835909 : Nat.Prime 42334835909 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,31,1553,219839]},
    .lucas {root := 3, primeFactors := [2,97]},
    .lucas {root := 7, primeFactors := [2,109919]},
    .lucas {root := 17, primeFactors := [2,54959]},
    .lucas {root := 7, primeFactors := [2,27479]},
    .lucas {root := 7, primeFactors := [2,11,1249]},
    .lucas {root := 7, primeFactors := [2,3,13]}])

theorem pr42335536447 : Nat.Prime 42335536447 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,7,31,1069,10139]},
    .lucas {root := 6, primeFactors := [2,3,89]},
    .lucas {root := 2, primeFactors := [2,37,137]}])

theorem pr42343942807 : Nat.Prime 42343942807 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,11,23762033]},
    .lucas {root := 3, primeFactors := [2,7,212161]},
    .lucas {root := 7, primeFactors := [2,3,5,13,17]}])

theorem pr42349932077 : Nat.Prime 42349932077 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,76717,138007]},
    .lucas {root := 2, primeFactors := [2,3,2131]},
    .lucas {root := 2, primeFactors := [2,3,5,71]},
    .lucas {root := 3, primeFactors := [2,3,11,17,41]}])

theorem pr42353306357 : Nat.Prime 42353306357 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,547,19357087]},
    .lucas {root := 3, primeFactors := [2,3,7,19,127,191]}])

theorem pr42360525869 : Nat.Prime 42360525869 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,101837,103991]},
    .lucas {root := 5, primeFactors := [2,7,3637]},
    .lucas {root := 2, primeFactors := [2,3,101]},
    .lucas {root := 19, primeFactors := [2,5,10399]},
    .lucas {root := 6, primeFactors := [2,3,1733]},
    .lucas {root := 2, primeFactors := [2,433]}])

theorem pr42360766207 : Nat.Prime 42360766207 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,11,47,13655953]},
    .lucas {root := 5, primeFactors := [2,3,41,257]}])

theorem pr42360789287 : Nat.Prime 42360789287 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,701,30214543]},
    .lucas {root := 6, primeFactors := [2,3,17,296221]},
    .lucas {root := 2, primeFactors := [2,3,5,4937]},
    .lucas {root := 3, primeFactors := [2,617]}])

theorem pr42361188179 : Nat.Prime 42361188179 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,44041,480929]},
    .lucas {root := 11, primeFactors := [2,3,5,367]},
    .lucas {root := 6, primeFactors := [2,7,19,113]}])

theorem pr42363766057 : Nat.Prime 42363766057 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,23,76745953]},
    .lucas {root := 5, primeFactors := [2,3,266479]},
    .lucas {root := 3, primeFactors := [2,3,23,1931]},
    .lucas {root := 2, primeFactors := [2,5,193]}])

theorem pr42365492899 : Nat.Prime 42365492899 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,79,89378677]},
    .lucas {root := 2, primeFactors := [2,3,2482741]},
    .lucas {root := 2, primeFactors := [2,3,5,13,1061]},
    .lucas {root := 2, primeFactors := [2,5,53]}])

theorem pr42365493787 : Nat.Prime 42365493787 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,11,991,13219]},
    .lucas {root := 3, primeFactors := [2,3,2203]},
    .lucas {root := 5, primeFactors := [2,3,367]}])

theorem pr42369800989 : Nat.Prime 42369800989 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,251,14066999]},
    .lucas {root := 7, primeFactors := [2,11,193,3313]},
    .lucas {root := 10, primeFactors := [2,3,23]}])

theorem pr42376551187 : Nat.Prime 42376551187 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,20599,342869]},
    .lucas {root := 3, primeFactors := [2,3,3433]},
    .lucas {root := 5, primeFactors := [2,3,11,13]},
    .lucas {root := 2, primeFactors := [2,85717]},
    .lucas {root := 2, primeFactors := [2,3,2381]},
    .lucas {root := 3, primeFactors := [2,5,7,17]}])

theorem pr42377430947 : Nat.Prime 42377430947 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,21188715473]},
    .lucas {root := 3, primeFactors := [2,487,2719291]},
    .lucas {root := 2, primeFactors := [2,3,5,7,23,563]}])

theorem pr42379639699 : Nat.Prime 42379639699 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,11,642115753]},
    .lucas {root := 5, primeFactors := [2,3,1427,18749]},
    .lucas {root := 2, primeFactors := [2,23,31]},
    .lucas {root := 2, primeFactors := [2,43,109]}])

theorem pr42383379187 : Nat.Prime 42383379187 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,29,81194213]},
    .lucas {root := 2, primeFactors := [2,11,163,11321]},
    .lucas {root := 3, primeFactors := [2,5,283]}])

theorem pr42386484527 : Nat.Prime 42386484527 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,137,907,170557]},
    .lucas {root := 2, primeFactors := [2,3,61,233]}])

theorem pr42388009679 : Nat.Prime 42388009679 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,7,17,59,431237]},
    .lucas {root := 2, primeFactors := [2,13,8293]},
    .lucas {root := 2, primeFactors := [2,3,691]}])

theorem pr42388529569 : Nat.Prime 42388529569 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,3,7,11,461,1777]},
    .lucas {root := 5, primeFactors := [2,3,37]}])

theorem pr42388696739 : Nat.Prime 42388696739 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,21194348369]},
    .lucas {root := 3, primeFactors := [2,1861,711793]},
    .lucas {root := 2, primeFactors := [2,3,5,31]},
    .lucas {root := 5, primeFactors := [2,3,4943]},
    .lucas {root := 7, primeFactors := [2,7,353]}])

theorem pr42389774267 : Nat.Prime 42389774267 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,29,67,222619]},
    .lucas {root := 2, primeFactors := [2,3,11,3373]},
    .lucas {root := 5, primeFactors := [2,3,281]}])

theorem pr42392447959 : Nat.Prime 42392447959 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,1009343999]},
    .lucas {root := 11, primeFactors := [2,13,38820923]},
    .lucas {root := 5, primeFactors := [2,7,2772923]},
    .lucas {root := 2, primeFactors := [2,29,47809]},
    .lucas {root := 7, primeFactors := [2,3,83]}])

theorem pr42392531087 : Nat.Prime 42392531087 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,61,89,827,4721]},
    .lucas {root := 6, primeFactors := [2,5,59]}])

theorem pr42392788699 : Nat.Prime 42392788699 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,13,23,23630317]},
    .lucas {root := 2, primeFactors := [2,3,277,7109]},
    .lucas {root := 2, primeFactors := [2,1777]},
    .lucas {root := 5, primeFactors := [2,3,37]}])

theorem pr42395487157 : Nat.Prime 42395487157 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,11,53,224443]},
    .lucas {root := 2, primeFactors := [2,3,37,337]}])

theorem pr42400729487 : Nat.Prime 42400729487 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,17,61,20443939]},
    .lucas {root := 10, primeFactors := [2,3,3407323]},
    .lucas {root := 2, primeFactors := [2,3,503,1129]},
    .lucas {root := 11, primeFactors := [2,3,47]}])

theorem pr42400913557 : Nat.Prime 42400913557 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,4127,856169]},
    .lucas {root := 5, primeFactors := [2,2063]},
    .lucas {root := 5, primeFactors := [2,1031]},
    .lucas {root := 14, primeFactors := [2,5,103]},
    .lucas {root := 3, primeFactors := [2,107021]},
    .lucas {root := 7, primeFactors := [2,5,5351]},
    .lucas {root := 11, primeFactors := [2,5,107]}])

theorem pr42401648717 : Nat.Prime 42401648717 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,9791,154667]},
    .lucas {root := 11, primeFactors := [2,5,11,89]},
    .lucas {root := 2, primeFactors := [2,17,4549]},
    .lucas {root := 6, primeFactors := [2,3,379]}])

theorem pr42402658099 : Nat.Prime 42402658099 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,67,101,787,1327]},
    .lucas {root := 3, primeFactors := [2,3,13,17]}])

theorem pr42409613927 : Nat.Prime 42409613927 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,71,298659253]},
    .lucas {root := 2, primeFactors := [2,3,19,41,43,743]}])

theorem pr42410145839 : Nat.Prime 42410145839 := by
  primality (cert := .witnesses [.lucas {root := 19, primeFactors := [2,29,181,4039831]},
    .lucas {root := 6, primeFactors := [2,3,5,44887]},
    .lucas {root := 5, primeFactors := [2,3,7481]},
    .lucas {root := 6, primeFactors := [2,5,11,17]}])

theorem pr42410391479 : Nat.Prime 42410391479 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,7,13,1378841]},
    .lucas {root := 3, primeFactors := [2,5,34471]},
    .lucas {root := 6, primeFactors := [2,3,5,383]}])

theorem pr42420537119 : Nat.Prime 42420537119 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,29,101,7241471]},
    .lucas {root := 19, primeFactors := [2,5,19,38113]},
    .lucas {root := 7, primeFactors := [2,3,397]}])

theorem pr42423224747 : Nat.Prime 42423224747 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,43,70470473]},
    .lucas {root := 3, primeFactors := [2,41,214849]},
    .lucas {root := 17, primeFactors := [2,3,373]}])

theorem pr42428031119 : Nat.Prime 42428031119 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,11,739,2609671]},
    .lucas {root := 11, primeFactors := [2,3,5,7,17,43]}])

theorem pr42429555037 : Nat.Prime 42429555037 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,11,41,61,42841]},
    .lucas {root := 23, primeFactors := [2,3,5,7,17]}])

theorem pr42432400697 : Nat.Prime 42432400697 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,16363,46307]},
    .lucas {root := 2, primeFactors := [2,3,101]},
    .lucas {root := 2, primeFactors := [2,13,137]}])

theorem pr42434043479 : Nat.Prime 42434043479 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,13709,1547671]},
    .lucas {root := 2, primeFactors := [2,23,149]},
    .lucas {root := 3, primeFactors := [2,3,5,23,2243]},
    .lucas {root := 2, primeFactors := [2,19,59]}])

theorem pr42434754959 : Nat.Prime 42434754959 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,23,922494673]},
    .lucas {root := 10, primeFactors := [2,3,11,23,25321]},
    .lucas {root := 19, primeFactors := [2,3,5,211]}])

theorem pr42435720937 : Nat.Prime 42435720937 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,7,28065953]},
    .lucas {root := 3, primeFactors := [2,83,10567]},
    .lucas {root := 6, primeFactors := [2,3,587]}])

theorem pr42440999189 : Nat.Prime 42440999189 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,17,7691,11593]},
    .lucas {root := 2, primeFactors := [2,5,769]},
    .lucas {root := 5, primeFactors := [2,3,7,23]}])

theorem pr42441997067 : Nat.Prime 42441997067 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,3031571219]},
    .lucas {root := 2, primeFactors := [2,13,116598893]},
    .lucas {root := 2, primeFactors := [2,359,81197]},
    .lucas {root := 2, primeFactors := [2,53,383]}])

theorem pr42442402879 : Nat.Prime 42442402879 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,17,41,3382943]},
    .lucas {root := 5, primeFactors := [2,59,28669]},
    .lucas {root := 6, primeFactors := [2,3,2389]},
    .lucas {root := 2, primeFactors := [2,3,199]}])

theorem pr42443194777 : Nat.Prime 42443194777 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,1171,1510219]},
    .lucas {root := 2, primeFactors := [2,3,5,13]},
    .lucas {root := 3, primeFactors := [2,3,27967]},
    .lucas {root := 3, primeFactors := [2,3,59,79]}])

theorem pr42445299199 : Nat.Prime 42445299199 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7074216533]},
    .lucas {root := 2, primeFactors := [2,1768554133]},
    .lucas {root := 2, primeFactors := [2,3,17,157,55219]},
    .lucas {root := 2, primeFactors := [2,3,9203]},
    .lucas {root := 2, primeFactors := [2,43,107]}])

theorem pr42448116547 : Nat.Prime 42448116547 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,11,277,773951]},
    .lucas {root := 19, primeFactors := [2,5,23,673]}])

theorem pr42451475767 : Nat.Prime 42451475767 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,1010749423]},
    .lucas {root := 3, primeFactors := [2,3,19,359,24697]},
    .lucas {root := 5, primeFactors := [2,3,7]}])

theorem pr42459104329 : Nat.Prime 42459104329 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,53,33379799]},
    .lucas {root := 13, primeFactors := [2,71,235069]},
    .lucas {root := 2, primeFactors := [2,3,19,1031]},
    .lucas {root := 14, primeFactors := [2,5,103]}])

theorem pr42463161157 : Nat.Prime 42463161157 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,13,61,97,179,257]}])

theorem pr42469501079 : Nat.Prime 42469501079 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,21234750539]},
    .lucas {root := 2, primeFactors := [2,97,577,189701]},
    .lucas {root := 2, primeFactors := [2,5,7,271]}])

theorem pr42469677247 : Nat.Prime 42469677247 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,197,35930353]},
    .lucas {root := 10, primeFactors := [2,3,97,7717]},
    .lucas {root := 2, primeFactors := [2,3,643]}])

theorem pr42472932979 : Nat.Prime 42472932979 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,233,4340173]},
    .lucas {root := 2, primeFactors := [2,3,101,3581]},
    .lucas {root := 2, primeFactors := [2,5,179]}])

theorem pr42477551659 : Nat.Prime 42477551659 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,2609,100501]},
    .lucas {root := 3, primeFactors := [2,163]},
    .lucas {root := 2, primeFactors := [2,3,5,67]}])

theorem pr42479606789 : Nat.Prime 42479606789 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11243,944579]},
    .lucas {root := 5, primeFactors := [2,7,11,73]},
    .lucas {root := 2, primeFactors := [2,472289]},
    .lucas {root := 3, primeFactors := [2,14759]},
    .lucas {root := 17, primeFactors := [2,47,157]}])

theorem pr42480302477 : Nat.Prime 42480302477 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,659,2069,7789]},
    .lucas {root := 2, primeFactors := [2,11,47]},
    .lucas {root := 2, primeFactors := [2,3,11,59]}])

theorem pr42480384179 : Nat.Prime 42480384179 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,79,127,179,11827]},
    .lucas {root := 2, primeFactors := [2,3,73]}])

theorem pr42484845947 : Nat.Prime 42484845947 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,21242422973]},
    .lucas {root := 2, primeFactors := [2,113,46996511]},
    .lucas {root := 7, primeFactors := [2,5,11,427241]},
    .lucas {root := 3, primeFactors := [2,5,11,971]}])

theorem pr42488147389 : Nat.Prime 42488147389 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,23,153942563]},
    .lucas {root := 2, primeFactors := [2,191,402991]},
    .lucas {root := 3, primeFactors := [2,3,5,7,19,101]}])

theorem pr42491321489 : Nat.Prime 42491321489 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,11,859,40151]},
    .lucas {root := 11, primeFactors := [2,5,11,73]}])

theorem pr42499949839 : Nat.Prime 42499949839 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,23,53,131,44357]},
    .lucas {root := 2, primeFactors := [2,13,853]}])

theorem pr42500001559 : Nat.Prime 42500001559 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,769,1315871]},
    .lucas {root := 7, primeFactors := [2,5,181,727]}])

theorem pr42503188037 : Nat.Prime 42503188037 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,167,63627527]},
    .lucas {root := 5, primeFactors := [2,31813763]},
    .lucas {root := 2, primeFactors := [2,89,367,487]}])

theorem pr42509962877 : Nat.Prime 42509962877 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,10627490719]},
    .lucas {root := 12, primeFactors := [2,3,13,353,128659]},
    .lucas {root := 11, primeFactors := [2,3,41,523]}])

theorem pr42517426579 : Nat.Prime 42517426579 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,11,1583,406951]},
    .lucas {root := 5, primeFactors := [2,7,113]},
    .lucas {root := 6, primeFactors := [2,3,5,2713]},
    .lucas {root := 5, primeFactors := [2,3,113]}])

theorem pr42519522887 : Nat.Prime 42519522887 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,179,2113,56209]},
    .lucas {root := 5, primeFactors := [2,3,11]},
    .lucas {root := 7, primeFactors := [2,3,1171]},
    .lucas {root := 2, primeFactors := [2,3,5,13]}])

theorem pr42519710269 : Nat.Prime 42519710269 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,56243003]},
    .lucas {root := 2, primeFactors := [2,19,1480079]},
    .lucas {root := 19, primeFactors := [2,53,13963]},
    .lucas {root := 3, primeFactors := [2,3,13,179]}])

theorem pr42521610839 : Nat.Prime 42521610839 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,7,3037257917]},
    .lucas {root := 3, primeFactors := [2,7,11,23,107,4007]},
    .lucas {root := 5, primeFactors := [2,2003]},
    .lucas {root := 5, primeFactors := [2,7,11,13]}])

theorem pr42522028267 : Nat.Prime 42522028267 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,199,35613089]},
    .lucas {root := 6, primeFactors := [2,7,173,919]}])

theorem pr42524299907 : Nat.Prime 42524299907 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,11,1932922723]},
    .lucas {root := 3, primeFactors := [2,3,3191,100957]},
    .lucas {root := 11, primeFactors := [2,5,11,29]},
    .lucas {root := 2, primeFactors := [2,3,47,179]}])

theorem pr42525848587 : Nat.Prime 42525848587 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,13,67,8137361]},
    .lucas {root := 6, primeFactors := [2,5,7,11,1321]},
    .lucas {root := 13, primeFactors := [2,3,5,11]}])

theorem pr42526059437 : Nat.Prime 42526059437 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,17,499,25577]},
    .lucas {root := 3, primeFactors := [2,23,139]}])

theorem pr42527242717 : Nat.Prime 42527242717 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,7,59,167,51383]},
    .lucas {root := 5, primeFactors := [2,23,1117]},
    .lucas {root := 2, primeFactors := [2,3,31]}])

theorem pr42528155779 : Nat.Prime 42528155779 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,827,2856923]},
    .lucas {root := 2, primeFactors := [2,23,173,359]}])

theorem pr42528798769 : Nat.Prime 42528798769 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,211,4199131]},
    .lucas {root := 10, primeFactors := [2,3,5,13,37,97]}])

theorem pr42530329969 : Nat.Prime 42530329969 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,3,7,31,53,77041]},
    .lucas {root := 7, primeFactors := [2,3,5,107]}])

theorem pr42531375527 : Nat.Prime 42531375527 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,21265687763]},
    .lucas {root := 2, primeFactors := [2,11,29,33331799]},
    .lucas {root := 7, primeFactors := [2,17,503,1949]},
    .lucas {root := 2, primeFactors := [2,487]}])

theorem pr42531621679 : Nat.Prime 42531621679 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,7,13,241,107741]},
    .lucas {root := 3, primeFactors := [2,5,5387]},
    .lucas {root := 2, primeFactors := [2,2693]},
    .lucas {root := 2, primeFactors := [2,673]}])

theorem pr42533086069 : Nat.Prime 42533086069 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,11,421,859]}])

theorem pr42535773037 : Nat.Prime 42535773037 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7507,157393]},
    .lucas {root := 2, primeFactors := [2,3,139]},
    .lucas {root := 5, primeFactors := [2,3,1093]},
    .lucas {root := 5, primeFactors := [2,3,7,13]}])

theorem pr42537837977 : Nat.Prime 42537837977 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,83,64063009]},
    .lucas {root := 7, primeFactors := [2,3,53,1399]},
    .lucas {root := 13, primeFactors := [2,3,233]}])

theorem pr42540036499 : Nat.Prime 42540036499 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,73,2381,13597]},
    .lucas {root := 3, primeFactors := [2,5,7,17]},
    .lucas {root := 5, primeFactors := [2,3,11,103]}])

theorem pr42542615029 : Nat.Prime 42542615029 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,3545217919]},
    .lucas {root := 3, primeFactors := [2,3,11,1181,15161]},
    .lucas {root := 7, primeFactors := [2,5,59]},
    .lucas {root := 3, primeFactors := [2,5,379]}])

theorem pr42545567017 : Nat.Prime 42545567017 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,590910653]},
    .lucas {root := 2, primeFactors := [2,147727663]},
    .lucas {root := 6, primeFactors := [2,3,1907,12911]},
    .lucas {root := 2, primeFactors := [2,953]},
    .lucas {root := 23, primeFactors := [2,5,1291]},
    .lucas {root := 2, primeFactors := [2,3,5,43]}])

theorem pr42546882779 : Nat.Prime 42546882779 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,21273441389]},
    .lucas {root := 2, primeFactors := [2,21661,245527]},
    .lucas {root := 2, primeFactors := [2,3,5,19]},
    .lucas {root := 3, primeFactors := [2,3,151,271]}])

theorem pr42548704129 : Nat.Prime 42548704129 := by
  primality (cert := .witnesses [.lucas {root := 22, primeFactors := [2,3,7,5276377]},
    .lucas {root := 5, primeFactors := [2,3,7,19,29]}])

theorem pr42549077117 : Nat.Prime 42549077117 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,13,116893069]},
    .lucas {root := 2, primeFactors := [2,3,9741089]},
    .lucas {root := 3, primeFactors := [2,7,43487]},
    .lucas {root := 5, primeFactors := [2,17,1279]},
    .lucas {root := 3, primeFactors := [2,3,71]}])

theorem pr42557361047 : Nat.Prime 42557361047 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,21278680523]},
    .lucas {root := 2, primeFactors := [2,11,89,1289,8431]},
    .lucas {root := 6, primeFactors := [2,7,23]},
    .lucas {root := 3, primeFactors := [2,3,5,281]}])

theorem pr42559486369 : Nat.Prime 42559486369 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,3,7,83,763043]},
    .lucas {root := 2, primeFactors := [2,7,54503]},
    .lucas {root := 7, primeFactors := [2,7,17,229]}])

theorem pr42560911387 : Nat.Prime 42560911387 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,29,2129,5471]},
    .lucas {root := 3, primeFactors := [2,7,19]},
    .lucas {root := 7, primeFactors := [2,5,547]}])

theorem pr42562287419 : Nat.Prime 42562287419 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,59,179,287867]},
    .lucas {root := 2, primeFactors := [2,31,4643]},
    .lucas {root := 5, primeFactors := [2,11,211]}])

theorem pr42562411049 : Nat.Prime 42562411049 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,5320301381]},
    .lucas {root := 2, primeFactors := [2,5,266015069]},
    .lucas {root := 2, primeFactors := [2,11,6045797]},
    .lucas {root := 2, primeFactors := [2,1511449]},
    .lucas {root := 29, primeFactors := [2,3,71,887]}])

theorem pr42563668747 : Nat.Prime 42563668747 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,67,127,823,1013]}])

theorem pr42563743219 : Nat.Prime 42563743219 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,788217467]},
    .lucas {root := 2, primeFactors := [2,293,907,1483]},
    .lucas {root := 2, primeFactors := [2,3,13,19]}])

theorem pr42563926399 : Nat.Prime 42563926399 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,617,691,2377]},
    .lucas {root := 5, primeFactors := [2,3,11]}])

theorem pr42568638379 : Nat.Prime 42568638379 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,7,29,131,38113]},
    .lucas {root := 7, primeFactors := [2,3,397]}])

theorem pr42570958039 : Nat.Prime 42570958039 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,7,61,127,18691]},
    .lucas {root := 3, primeFactors := [2,3,5,7,89]}])

theorem pr42572385307 : Nat.Prime 42572385307 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,11,137,1569431]},
    .lucas {root := 13, primeFactors := [2,5,156943]},
    .lucas {root := 3, primeFactors := [2,3,8719]},
    .lucas {root := 3, primeFactors := [2,3,1453]},
    .lucas {root := 2, primeFactors := [2,3,11]}])

theorem pr42573929249 : Nat.Prime 42573929249 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,251,5300539]},
    .lucas {root := 3, primeFactors := [2,3,883423]},
    .lucas {root := 3, primeFactors := [2,3,17,2887]},
    .lucas {root := 5, primeFactors := [2,3,13,37]}])

theorem pr42574654579 : Nat.Prime 42574654579 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,43,277,595733]},
    .lucas {root := 2, primeFactors := [2,148933]},
    .lucas {root := 6, primeFactors := [2,3,7,197]}])

theorem pr42579753449 : Nat.Prime 42579753449 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,607,8768483]},
    .lucas {root := 2, primeFactors := [2,37,118493]},
    .lucas {root := 2, primeFactors := [2,11,2693]},
    .lucas {root := 2, primeFactors := [2,673]}])

theorem pr42582237079 : Nat.Prime 42582237079 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,71,89,1123127]},
    .lucas {root := 5, primeFactors := [2,137,4099]},
    .lucas {root := 2, primeFactors := [2,3,683]}])

theorem pr42582382309 : Nat.Prime 42582382309 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,1182843953]},
    .lucas {root := 3, primeFactors := [2,17,4348691]},
    .lucas {root := 2, primeFactors := [2,5,61,7129]},
    .lucas {root := 7, primeFactors := [2,3,11]}])

theorem pr42582879697 : Nat.Prime 42582879697 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,7,23,5510207]},
    .lucas {root := 5, primeFactors := [2,13,211931]},
    .lucas {root := 2, primeFactors := [2,5,21193]},
    .lucas {root := 11, primeFactors := [2,3,883]}])

theorem pr42584804189 : Nat.Prime 42584804189 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,10646201047]},
    .lucas {root := 3, primeFactors := [2,3,13,61,2237537]},
    .lucas {root := 6, primeFactors := [2,7,1427]},
    .lucas {root := 2, primeFactors := [2,23,31]}])

theorem pr42586573957 : Nat.Prime 42586573957 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,23,919,167899]},
    .lucas {root := 3, primeFactors := [2,3,27983]},
    .lucas {root := 5, primeFactors := [2,17,823]}])

theorem pr42595498019 : Nat.Prime 42595498019 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,821,25941229]},
    .lucas {root := 6, primeFactors := [2,3,2161769]},
    .lucas {root := 6, primeFactors := [2,7,38603]},
    .lucas {root := 2, primeFactors := [2,19301]},
    .lucas {root := 2, primeFactors := [2,5,193]}])

theorem pr42596410427 : Nat.Prime 42596410427 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,93371,228103]},
    .lucas {root := 2, primeFactors := [2,5,9337]},
    .lucas {root := 5, primeFactors := [2,3,389]},
    .lucas {root := 3, primeFactors := [2,3,7,5431]},
    .lucas {root := 3, primeFactors := [2,3,5,181]}])

theorem pr42601523879 : Nat.Prime 42601523879 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,41,519530779]},
    .lucas {root := 3, primeFactors := [2,3,13,17,61,2141]},
    .lucas {root := 2, primeFactors := [2,5,107]}])

theorem pr42602625847 : Nat.Prime 42602625847 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,11,215164777]},
    .lucas {root := 5, primeFactors := [2,3,43,208493]},
    .lucas {root := 2, primeFactors := [2,47,1109]},
    .lucas {root := 2, primeFactors := [2,277]}])

theorem pr42605742827 : Nat.Prime 42605742827 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,21302871413]},
    .lucas {root := 2, primeFactors := [2,283,18818791]},
    .lucas {root := 15, primeFactors := [2,3,5,627293]},
    .lucas {root := 2, primeFactors := [2,156823]},
    .lucas {root := 3, primeFactors := [2,3,59,443]}])

theorem pr42609177539 : Nat.Prime 42609177539 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,31,53,1607,8069]},
    .lucas {root := 5, primeFactors := [2,11,73]},
    .lucas {root := 2, primeFactors := [2,2017]},
    .lucas {root := 5, primeFactors := [2,3,7]}])

theorem pr42612772207 : Nat.Prime 42612772207 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,36007,197243]},
    .lucas {root := 3, primeFactors := [2,3,17,353]},
    .lucas {root := 2, primeFactors := [2,98621]},
    .lucas {root := 7, primeFactors := [2,5,4931]},
    .lucas {root := 6, primeFactors := [2,5,17,29]}])

theorem pr42618486289 : Nat.Prime 42618486289 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,7,47,2698739]},
    .lucas {root := 2, primeFactors := [2,7,192767]},
    .lucas {root := 5, primeFactors := [2,7,281]}])

theorem pr42618578129 : Nat.Prime 42618578129 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,7,17,22383707]},
    .lucas {root := 2, primeFactors := [2,61,183473]},
    .lucas {root := 3, primeFactors := [2,11467]},
    .lucas {root := 5, primeFactors := [2,3,7,13]}])

theorem pr42619872989 : Nat.Prime 42619872989 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,7,11,23,6016357]},
    .lucas {root := 2, primeFactors := [2,3,31,599]}])

theorem pr42620460517 : Nat.Prime 42620460517 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,1183901681]},
    .lucas {root := 3, primeFactors := [2,5,13,1138367]},
    .lucas {root := 5, primeFactors := [2,19,29,1033]},
    .lucas {root := 5, primeFactors := [2,3,43]}])

theorem pr42622206467 : Nat.Prime 42622206467 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,7,31,73,197,6829]},
    .lucas {root := 2, primeFactors := [2,3,569]}])

theorem pr42623080207 : Nat.Prime 42623080207 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,97,797,13127]},
    .lucas {root := 5, primeFactors := [2,6563]},
    .lucas {root := 5, primeFactors := [2,17,193]}])

theorem pr42631321147 : Nat.Prime 42631321147 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,23,367,841751]},
    .lucas {root := 7, primeFactors := [2,5,7,13,37]}])

theorem pr42635174059 : Nat.Prime 42635174059 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,2368620781]},
    .lucas {root := 10, primeFactors := [2,3,5,73,540781]},
    .lucas {root := 2, primeFactors := [2,3,5,9013]},
    .lucas {root := 5, primeFactors := [2,3,751]}])

theorem pr42636702197 : Nat.Prime 42636702197 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,969015959]},
    .lucas {root := 7, primeFactors := [2,484507979]},
    .lucas {root := 2, primeFactors := [2,977,247957]},
    .lucas {root := 2, primeFactors := [2,3,20663]},
    .lucas {root := 5, primeFactors := [2,10331]},
    .lucas {root := 2, primeFactors := [2,5,1033]},
    .lucas {root := 5, primeFactors := [2,3,43]}])

theorem pr42638671919 : Nat.Prime 42638671919 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,82781,257539]},
    .lucas {root := 2, primeFactors := [2,5,4139]},
    .lucas {root := 2, primeFactors := [2,2069]},
    .lucas {root := 2, primeFactors := [2,11,47]},
    .lucas {root := 2, primeFactors := [2,3,42923]},
    .lucas {root := 2, primeFactors := [2,11,1951]},
    .lucas {root := 3, primeFactors := [2,3,5,13]}])

theorem pr42640037399 : Nat.Prime 42640037399 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,7,17,10538813]},
    .lucas {root := 2, primeFactors := [2,431,6113]},
    .lucas {root := 3, primeFactors := [2,191]}])

theorem pr42641153189 : Nat.Prime 42641153189 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,257,41479721]},
    .lucas {root := 3, primeFactors := [2,5,1036993]},
    .lucas {root := 5, primeFactors := [2,3,11,491]}])

theorem pr42645022687 : Nat.Prime 42645022687 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,338452561]},
    .lucas {root := 11, primeFactors := [2,3,5,156691]},
    .lucas {root := 2, primeFactors := [2,3,5,1741]},
    .lucas {root := 2, primeFactors := [2,3,5,29]}])

theorem pr42648548597 : Nat.Prime 42648548597 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,10662137149]},
    .lucas {root := 2, primeFactors := [2,3,13,31,109,113,179]}])

theorem pr42652540747 : Nat.Prime 42652540747 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,2369585597]},
    .lucas {root := 2, primeFactors := [2,7,17,4978121]},
    .lucas {root := 3, primeFactors := [2,5,7,23,773]}])

theorem pr42653787719 : Nat.Prime 42653787719 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,21326893859]},
    .lucas {root := 2, primeFactors := [2,31,769,447311]},
    .lucas {root := 13, primeFactors := [2,5,41,1091]},
    .lucas {root := 2, primeFactors := [2,5,109]}])

theorem pr42656579767 : Nat.Prime 42656579767 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,2369809987]},
    .lucas {root := 2, primeFactors := [2,3,394968331]},
    .lucas {root := 3, primeFactors := [2,3,5,43,102059]},
    .lucas {root := 2, primeFactors := [2,11,4639]},
    .lucas {root := 3, primeFactors := [2,3,773]}])

theorem pr42657503569 : Nat.Prime 42657503569 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,439,2024369]},
    .lucas {root := 3, primeFactors := [2,23,5501]},
    .lucas {root := 2, primeFactors := [2,5,11]}])

theorem pr42657960227 : Nat.Prime 42657960227 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,17,1193,150239]},
    .lucas {root := 3, primeFactors := [2,149]},
    .lucas {root := 11, primeFactors := [2,11,6829]},
    .lucas {root := 2, primeFactors := [2,3,569]}])

theorem pr42661682029 : Nat.Prime 42661682029 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,7,24184627]},
    .lucas {root := 2, primeFactors := [2,3,509,7919]},
    .lucas {root := 7, primeFactors := [2,37,107]}])

theorem pr42662211037 : Nat.Prime 42662211037 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,31,149,769687]},
    .lucas {root := 3, primeFactors := [2,3,163,787]}])

theorem pr42670609759 : Nat.Prime 42670609759 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,47,211,11383]},
    .lucas {root := 5, primeFactors := [2,3,7,271]}])

theorem pr42671649659 : Nat.Prime 42671649659 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,73,97,273919]},
    .lucas {root := 3, primeFactors := [2,3,71,643]}])

theorem pr42672892259 : Nat.Prime 42672892259 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,21336446129]},
    .lucas {root := 3, primeFactors := [2,83,16066601]},
    .lucas {root := 7, primeFactors := [2,5,11,67,109]}])

theorem pr42673106249 : Nat.Prime 42673106249 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,1667,3199843]},
    .lucas {root := 2, primeFactors := [2,7,17]},
    .lucas {root := 2, primeFactors := [2,3,17,10457]},
    .lucas {root := 3, primeFactors := [2,1307]},
    .lucas {root := 2, primeFactors := [2,653]}])

theorem pr42673978097 : Nat.Prime 42673978097 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,23,115961897]},
    .lucas {root := 3, primeFactors := [2,17,852661]},
    .lucas {root := 11, primeFactors := [2,3,5,1579]},
    .lucas {root := 3, primeFactors := [2,3,263]}])

theorem pr42674754557 : Nat.Prime 42674754557 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,1524098377]},
    .lucas {root := 10, primeFactors := [2,3,19,37,10037]},
    .lucas {root := 2, primeFactors := [2,13,193]}])

theorem pr42674924329 : Nat.Prime 42674924329 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,3,1778121847]},
    .lucas {root := 3, primeFactors := [2,3,4591,21517]},
    .lucas {root := 11, primeFactors := [2,3,5,17]},
    .lucas {root := 5, primeFactors := [2,3,11,163]}])

theorem pr42678088087 : Nat.Prime 42678088087 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,7113014681]},
    .lucas {root := 3, primeFactors := [2,5,37,233,20627]},
    .lucas {root := 2, primeFactors := [2,10313]},
    .lucas {root := 3, primeFactors := [2,1289]},
    .lucas {root := 6, primeFactors := [2,7,23]}])

theorem pr42678201637 : Nat.Prime 42678201637 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,7,169357943]},
    .lucas {root := 5, primeFactors := [2,13,38543]},
    .lucas {root := 5, primeFactors := [2,7,2753]},
    .lucas {root := 3, primeFactors := [2,43]}])

theorem pr42679602737 : Nat.Prime 42679602737 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,2667475171]},
    .lucas {root := 3, primeFactors := [2,3,5,19,41,38047]},
    .lucas {root := 3, primeFactors := [2,3,17,373]}])

theorem pr42681436547 : Nat.Prime 42681436547 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,17,29,797,7759]},
    .lucas {root := 3, primeFactors := [2,3,431]}])

theorem pr42682658407 : Nat.Prime 42682658407 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,62401,114001]},
    .lucas {root := 17, primeFactors := [2,3,5,13]},
    .lucas {root := 7, primeFactors := [2,3,5,19]}])

theorem pr42685704119 : Nat.Prime 42685704119 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,21342852059]},
    .lucas {root := 2, primeFactors := [2,11,970129639]},
    .lucas {root := 6, primeFactors := [2,3,79,682229]},
    .lucas {root := 2, primeFactors := [2,170557]},
    .lucas {root := 2, primeFactors := [2,3,61,233]}])

theorem pr42686907047 : Nat.Prime 42686907047 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,7,3049064789]},
    .lucas {root := 10, primeFactors := [2,7,11,557,2539]},
    .lucas {root := 2, primeFactors := [2,3,47]}])

theorem pr42688753837 : Nat.Prime 42688753837 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,8747,406699]},
    .lucas {root := 2, primeFactors := [2,4373]},
    .lucas {root := 2, primeFactors := [2,1093]},
    .lucas {root := 5, primeFactors := [2,3,7,13]},
    .lucas {root := 2, primeFactors := [2,3,67783]},
    .lucas {root := 3, primeFactors := [2,3,11,13,79]}])

theorem pr42692089367 : Nat.Prime 42692089367 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,73,292411571]},
    .lucas {root := 2, primeFactors := [2,5,11,2658287]},
    .lucas {root := 5, primeFactors := [2,1329143]},
    .lucas {root := 5, primeFactors := [2,664571]},
    .lucas {root := 2, primeFactors := [2,5,66457]},
    .lucas {root := 5, primeFactors := [2,3,13,71]}])

theorem pr42695682017 : Nat.Prime 42695682017 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,13,102633851]},
    .lucas {root := 6, primeFactors := [2,5,11,191,977]}])

theorem pr42698766797 : Nat.Prime 42698766797 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,1109,196439]},
    .lucas {root := 2, primeFactors := [2,277]},
    .lucas {root := 11, primeFactors := [2,11,8929]},
    .lucas {root := 11, primeFactors := [2,3,31]}])

theorem pr42699053209 : Nat.Prime 42699053209 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,7,254161031]},
    .lucas {root := 11, primeFactors := [2,5,137,185519]},
    .lucas {root := 11, primeFactors := [2,23,37,109]}])

theorem pr42699299557 : Nat.Prime 42699299557 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,20743,171541]},
    .lucas {root := 5, primeFactors := [2,3,3457]},
    .lucas {root := 7, primeFactors := [2,3]},
    .lucas {root := 10, primeFactors := [2,3,5,953]}])

theorem pr42700477657 : Nat.Prime 42700477657 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,29,61351261]},
    .lucas {root := 6, primeFactors := [2,3,5,89,11489]},
    .lucas {root := 3, primeFactors := [2,359]}])

theorem pr42702169577 : Nat.Prime 42702169577 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,11,17,28544231]},
    .lucas {root := 11, primeFactors := [2,5,11,13,19961]},
    .lucas {root := 6, primeFactors := [2,5,499]}])

theorem pr42702541949 : Nat.Prime 42702541949 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,139,167,41809]},
    .lucas {root := 21, primeFactors := [2,3,13,67]}])

theorem pr42706287629 : Nat.Prime 42706287629 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,10676571907]},
    .lucas {root := 2, primeFactors := [2,3,7,11,13,997,1783]},
    .lucas {root := 10, primeFactors := [2,3,11]}])

theorem pr42706699729 : Nat.Prime 42706699729 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,7,11,173,66791]},
    .lucas {root := 7, primeFactors := [2,5,6679]},
    .lucas {root := 7, primeFactors := [2,3,7,53]}])

theorem pr42707974579 : Nat.Prime 42707974579 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7117995763]},
    .lucas {root := 3, primeFactors := [2,3,12653,31253]},
    .lucas {root := 2, primeFactors := [2,3163]},
    .lucas {root := 3, primeFactors := [2,3,17,31]},
    .lucas {root := 2, primeFactors := [2,13,601]}])

theorem pr42708625009 : Nat.Prime 42708625009 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,7,751,24179]},
    .lucas {root := 2, primeFactors := [2,7,11,157]}])

theorem pr42708792557 : Nat.Prime 42708792557 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,2531,4218569]},
    .lucas {root := 2, primeFactors := [2,5,11,23]},
    .lucas {root := 3, primeFactors := [2,23,101,227]}])

theorem pr42709269919 : Nat.Prime 42709269919 := by
  primality (cert := .witnesses [.lucas {root := 23, primeFactors := [2,3,7,103,9872693]},
    .lucas {root := 2, primeFactors := [2,71,34763]},
    .lucas {root := 2, primeFactors := [2,7,13,191]}])

theorem pr42711560179 : Nat.Prime 42711560179 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,7,157,6477337]},
    .lucas {root := 5, primeFactors := [2,3,89963]},
    .lucas {root := 2, primeFactors := [2,31,1451]},
    .lucas {root := 2, primeFactors := [2,5,29]}])

theorem pr42714361597 : Nat.Prime 42714361597 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,61,58352953]},
    .lucas {root := 11, primeFactors := [2,3,7,19,101,181]}])

theorem pr42720145049 : Nat.Prime 42720145049 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,7,443,1722031]},
    .lucas {root := 3, primeFactors := [2,3,5,61,941]}])

theorem pr42720650537 : Nat.Prime 42720650537 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,907,5887631]},
    .lucas {root := 7, primeFactors := [2,5,7,241,349]}])

theorem pr42725370517 : Nat.Prime 42725370517 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,307,11597549]},
    .lucas {root := 2, primeFactors := [2,479,6053]},
    .lucas {root := 2, primeFactors := [2,17,89]}])

theorem pr42726184069 : Nat.Prime 42726184069 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,29,857,143263]},
    .lucas {root := 29, primeFactors := [2,3,7,379]}])

theorem pr42729897079 : Nat.Prime 42729897079 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,11,6719,32119]},
    .lucas {root := 11, primeFactors := [2,3359]},
    .lucas {root := 11, primeFactors := [2,23,73]},
    .lucas {root := 3, primeFactors := [2,3,53,101]}])

theorem pr42731340227 : Nat.Prime 42731340227 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3217,6641489]},
    .lucas {root := 5, primeFactors := [2,3,67]},
    .lucas {root := 3, primeFactors := [2,7,19,3121]},
    .lucas {root := 7, primeFactors := [2,3,5,13]}])

theorem pr42733553647 : Nat.Prime 42733553647 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,3853,264071]},
    .lucas {root := 2, primeFactors := [2,3,107]},
    .lucas {root := 11, primeFactors := [2,5,26407]},
    .lucas {root := 5, primeFactors := [2,3,163]}])

theorem pr42735138539 : Nat.Prime 42735138539 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,59,3391,106801]},
    .lucas {root := 3, primeFactors := [2,3,5,113]},
    .lucas {root := 11, primeFactors := [2,3,5,89]}])

theorem pr42735838987 : Nat.Prime 42735838987 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,59,4447,9049]},
    .lucas {root := 3, primeFactors := [2,3,13,19]},
    .lucas {root := 7, primeFactors := [2,3,13,29]}])

theorem pr42737372437 : Nat.Prime 42737372437 := by
  primality (cert := .witnesses [.lucas {root := 15, primeFactors := [2,3,11,323767973]},
    .lucas {root := 3, primeFactors := [2,11,7358363]},
    .lucas {root := 2, primeFactors := [2,11,59,5669]},
    .lucas {root := 3, primeFactors := [2,13,109]}])

theorem pr42752388709 : Nat.Prime 42752388709 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,41,357593]},
    .lucas {root := 3, primeFactors := [2,44699]},
    .lucas {root := 2, primeFactors := [2,22349]},
    .lucas {root := 2, primeFactors := [2,37,151]}])

theorem pr42753242459 : Nat.Prime 42753242459 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13001,1644229]},
    .lucas {root := 3, primeFactors := [2,5,13]},
    .lucas {root := 6, primeFactors := [2,3,45673]},
    .lucas {root := 5, primeFactors := [2,3,11,173]}])

theorem pr42756550379 : Nat.Prime 42756550379 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,21378275189]},
    .lucas {root := 2, primeFactors := [2,113,3643,12983]},
    .lucas {root := 2, primeFactors := [2,3,607]},
    .lucas {root := 5, primeFactors := [2,6491]},
    .lucas {root := 2, primeFactors := [2,5,11,59]}])

theorem pr42765278207 : Nat.Prime 42765278207 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,7,23,41,3239303]},
    .lucas {root := 5, primeFactors := [2,11,73,2017]},
    .lucas {root := 5, primeFactors := [2,3,7]}])

theorem pr42765774539 : Nat.Prime 42765774539 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,397,53861177]},
    .lucas {root := 3, primeFactors := [2,6732647]},
    .lucas {root := 5, primeFactors := [2,17,71,2789]},
    .lucas {root := 2, primeFactors := [2,17,41]}])

theorem pr42766668317 : Nat.Prime 42766668317 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,103,331,313603]},
    .lucas {root := 2, primeFactors := [2,3,52267]},
    .lucas {root := 2, primeFactors := [2,3,31,281]}])

theorem pr42767956747 : Nat.Prime 42767956747 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,5783,15217]},
    .lucas {root := 7, primeFactors := [2,7,59]},
    .lucas {root := 10, primeFactors := [2,3,317]}])

theorem pr42769373879 : Nat.Prime 42769373879 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,7,11,59,4707173]},
    .lucas {root := 2, primeFactors := [2,1176793]},
    .lucas {root := 11, primeFactors := [2,3,49033]},
    .lucas {root := 10, primeFactors := [2,3,227]}])

theorem pr42771644959 : Nat.Prime 42771644959 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,3251,313249]},
    .lucas {root := 6, primeFactors := [2,5,13]},
    .lucas {root := 7, primeFactors := [2,3,13,251]}])

theorem pr42771864959 : Nat.Prime 42771864959 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,1123,19043573]},
    .lucas {root := 2, primeFactors := [2,3,11,17]},
    .lucas {root := 2, primeFactors := [2,4760893]},
    .lucas {root := 2, primeFactors := [2,3,132247]},
    .lucas {root := 3, primeFactors := [2,3,31,79]}])

theorem pr42771983377 : Nat.Prime 42771983377 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,891082987]},
    .lucas {root := 2, primeFactors := [2,3,148513831]},
    .lucas {root := 3, primeFactors := [2,3,5,43,115127]},
    .lucas {root := 5, primeFactors := [2,11,5233]},
    .lucas {root := 10, primeFactors := [2,3,109]}])

theorem pr42773614769 : Nat.Prime 42773614769 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,2673350923]},
    .lucas {root := 2, primeFactors := [2,3,11,40505317]},
    .lucas {root := 2, primeFactors := [2,3,787,4289]},
    .lucas {root := 3, primeFactors := [2,67]}])

theorem pr42774453349 : Nat.Prime 42774453349 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,11,367,882967]},
    .lucas {root := 5, primeFactors := [2,3,7,21023]},
    .lucas {root := 5, primeFactors := [2,23,457]}])

theorem pr42776603809 : Nat.Prime 42776603809 := by
  primality (cert := .witnesses [.lucas {root := 17, primeFactors := [2,3,107,113,137,269]}])

theorem pr42782196227 : Nat.Prime 42782196227 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,11,17,31,89,5923]},
    .lucas {root := 2, primeFactors := [2,3,7,47]}])

theorem pr42782714059 : Nat.Prime 42782714059 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,29,211,166471]},
    .lucas {root := 3, primeFactors := [2,3,5,31,179]}])

theorem pr42786399559 : Nat.Prime 42786399559 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,7,373,2731163]},
    .lucas {root := 5, primeFactors := [2,7,29,31]}])

theorem pr42787533559 : Nat.Prime 42787533559 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,7,11,23,31,129893]},
    .lucas {root := 2, primeFactors := [2,7,4639]},
    .lucas {root := 3, primeFactors := [2,3,773]}])

theorem pr42787566637 : Nat.Prime 42787566637 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,211,16898723]},
    .lucas {root := 2, primeFactors := [2,8449361]},
    .lucas {root := 6, primeFactors := [2,5,31,3407]},
    .lucas {root := 5, primeFactors := [2,13,131]}])

theorem pr42787855819 : Nat.Prime 42787855819 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,2377103101]},
    .lucas {root := 17, primeFactors := [2,3,5,1009,7853]},
    .lucas {root := 2, primeFactors := [2,13,151]}])

theorem pr42792480337 : Nat.Prime 42792480337 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,4931,180797]},
    .lucas {root := 6, primeFactors := [2,5,17,29]},
    .lucas {root := 3, primeFactors := [2,7,11,587]}])

theorem pr42795102179 : Nat.Prime 42795102179 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,71,503,599153]},
    .lucas {root := 3, primeFactors := [2,37447]},
    .lucas {root := 3, primeFactors := [2,3,79]}])

theorem pr42797814529 : Nat.Prime 42797814529 := by
  primality (cert := .witnesses [.lucas {root := 13, primeFactors := [2,3,7,7960903]},
    .lucas {root := 5, primeFactors := [2,3,1326817]},
    .lucas {root := 11, primeFactors := [2,3,17,271]}])

theorem pr42803002397 : Nat.Prime 42803002397 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,11,3347,41521]},
    .lucas {root := 2, primeFactors := [2,7,239]},
    .lucas {root := 22, primeFactors := [2,3,5,173]}])

theorem pr42803583989 : Nat.Prime 42803583989 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,11,227,389591]},
    .lucas {root := 11, primeFactors := [2,5,38959]},
    .lucas {root := 3, primeFactors := [2,3,43,151]}])

theorem pr42808335637 : Nat.Prime 42808335637 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,11,324305573]},
    .lucas {root := 2, primeFactors := [2,41,463,4271]},
    .lucas {root := 7, primeFactors := [2,5,7,61]}])

theorem pr42811438727 : Nat.Prime 42811438727 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,7,3057959909]},
    .lucas {root := 2, primeFactors := [2,31,41,601487]},
    .lucas {root := 5, primeFactors := [2,300743]},
    .lucas {root := 5, primeFactors := [2,13,43,269]}])

theorem pr42812492119 : Nat.Prime 42812492119 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,11,1553,417691]},
    .lucas {root := 3, primeFactors := [2,97]},
    .lucas {root := 12, primeFactors := [2,3,5,7,13,17]}])

theorem pr42812518187 : Nat.Prime 42812518187 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,53,3457,116833]},
    .lucas {root := 7, primeFactors := [2,3]},
    .lucas {root := 5, primeFactors := [2,3,1217]},
    .lucas {root := 3, primeFactors := [2,19]}])

theorem pr42815855167 : Nat.Prime 42815855167 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,43,181,130981]},
    .lucas {root := 6, primeFactors := [2,3,5,37,59]}])

theorem pr42817341179 : Nat.Prime 42817341179 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,2393,8946373]},
    .lucas {root := 3, primeFactors := [2,13,23]},
    .lucas {root := 2, primeFactors := [2,3,745531]},
    .lucas {root := 2, primeFactors := [2,3,5,24851]},
    .lucas {root := 2, primeFactors := [2,5,7,71]}])

theorem pr42817589539 : Nat.Prime 42817589539 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,3,7136264923]},
    .lucas {root := 2, primeFactors := [2,3,41,29009207]},
    .lucas {root := 5, primeFactors := [2,797,18199]},
    .lucas {root := 11, primeFactors := [2,3,337]}])

theorem pr42820671149 : Nat.Prime 42820671149 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,79,199,521,1307]},
    .lucas {root := 2, primeFactors := [2,653]}])

theorem pr42822855727 : Nat.Prime 42822855727 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7,59,73,236729]},
    .lucas {root := 3, primeFactors := [2,127,233]}])

theorem pr42823056607 : Nat.Prime 42823056607 := by
  primality (cert := .witnesses [.lucas {root := 6, primeFactors := [2,3,11,443,601,2437]},
    .lucas {root := 2, primeFactors := [2,3,7,29]}])

theorem pr42829412917 : Nat.Prime 42829412917 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,229,401,38867]},
    .lucas {root := 2, primeFactors := [2,19433]},
    .lucas {root := 3, primeFactors := [2,7,347]}])

theorem pr42830289199 : Nat.Prime 42830289199 := by
  primality (cert := .witnesses [.lucas {root := 15, primeFactors := [2,3,173,281,48947]},
    .lucas {root := 2, primeFactors := [2,24473]},
    .lucas {root := 3, primeFactors := [2,7,19,23]}])

theorem pr42836201017 : Nat.Prime 42836201017 := by
  primality (cert := .witnesses [.lucas {root := 10, primeFactors := [2,3,7,31,421,2791]},
    .lucas {root := 6, primeFactors := [2,3,5,31]}])

theorem pr42837241417 : Nat.Prime 42837241417 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,113,1217,12979]},
    .lucas {root := 3, primeFactors := [2,19]},
    .lucas {root := 2, primeFactors := [2,3,7,103]}])

theorem pr42843308447 : Nat.Prime 42843308447 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,1451,14763373]},
    .lucas {root := 2, primeFactors := [2,5,29]},
    .lucas {root := 2, primeFactors := [2,3,13,101,937]}])

theorem pr42847450889 : Nat.Prime 42847450889 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,11,181,2690071]},
    .lucas {root := 6, primeFactors := [2,3,5,89669]},
    .lucas {root := 2, primeFactors := [2,29,773]}])

theorem pr42849670627 : Nat.Prime 42849670627 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,7,79,359,571]}])

theorem pr42852590587 : Nat.Prime 42852590587 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,13,183130729]},
    .lucas {root := 13, primeFactors := [2,3,11,693677]},
    .lucas {root := 2, primeFactors := [2,37,43,109]}])

theorem pr42853051229 : Nat.Prime 42853051229 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,13,1601,514739]},
    .lucas {root := 3, primeFactors := [2,5]},
    .lucas {root := 2, primeFactors := [2,7,36767]},
    .lucas {root := 5, primeFactors := [2,31,593]}])

theorem pr42855065257 : Nat.Prime 42855065257 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,461,3873379]},
    .lucas {root := 2, primeFactors := [2,3,19,61,557]}])

theorem pr42855873127 : Nat.Prime 42855873127 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,11,139,4671449]},
    .lucas {root := 3, primeFactors := [2,149,3919]},
    .lucas {root := 3, primeFactors := [2,3,653]}])

theorem pr42858059617 : Nat.Prime 42858059617 := by
  primality (cert := .witnesses [.lucas {root := 5, primeFactors := [2,3,149,998743]},
    .lucas {root := 6, primeFactors := [2,3,166457]},
    .lucas {root := 3, primeFactors := [2,20807]},
    .lucas {root := 5, primeFactors := [2,101,103]}])

theorem pr42859110319 : Nat.Prime 42859110319 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,7143185053]},
    .lucas {root := 2, primeFactors := [2,3,17,19,241,2549]},
    .lucas {root := 2, primeFactors := [2,7,13]}])

theorem pr42860033449 : Nat.Prime 42860033449 := by
  primality (cert := .witnesses [.lucas {root := 11, primeFactors := [2,3,24419,73133]},
    .lucas {root := 2, primeFactors := [2,29,421]},
    .lucas {root := 2, primeFactors := [2,47,389]}])

theorem pr42862080847 : Nat.Prime 42862080847 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,3,13,41,89,3673]},
    .lucas {root := 5, primeFactors := [2,3,17]}])

theorem pr42862312217 : Nat.Prime 42862312217 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,23,53,61,72053]},
    .lucas {root := 2, primeFactors := [2,18013]},
    .lucas {root := 2, primeFactors := [2,3,19,79]}])

theorem pr42866053739 : Nat.Prime 42866053739 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,21433026869]},
    .lucas {root := 2, primeFactors := [2,11,29,16797043]},
    .lucas {root := 2, primeFactors := [2,3,83,11243]},
    .lucas {root := 5, primeFactors := [2,7,11,73]}])

theorem pr42866630507 : Nat.Prime 42866630507 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,7,437414597]},
    .lucas {root := 2, primeFactors := [2,271,1489]},
    .lucas {root := 14, primeFactors := [2,3,31]}])

theorem pr42870109769 : Nat.Prime 42870109769 := by
  primality (cert := .witnesses [.lucas {root := 3, primeFactors := [2,23,157,547,2713]},
    .lucas {root := 5, primeFactors := [2,3,113]}])

theorem pr42872742707 : Nat.Prime 42872742707 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,173,123909661]},
    .lucas {root := 6, primeFactors := [2,3,5,7,43,2287]},
    .lucas {root := 19, primeFactors := [2,3,127]}])

theorem pr42875409719 : Nat.Prime 42875409719 := by
  primality (cert := .witnesses [.lucas {root := 7, primeFactors := [2,21437704859]},
    .lucas {root := 2, primeFactors := [2,29,257,601,2393]},
    .lucas {root := 3, primeFactors := [2,13,23]}])

theorem pr42878641027 : Nat.Prime 42878641027 := by
  primality (cert := .witnesses [.lucas {root := 2, primeFactors := [2,3,13,277,1984571]},
    .lucas {root := 2, primeFactors := [2,5,7,28351]},
    .lucas {root := 6, primeFactors := [2,3,5,7]}])

end DC1429
