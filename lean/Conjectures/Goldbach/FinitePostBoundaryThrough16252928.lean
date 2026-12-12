import Conjectures.Goldbach.FinitePostBoundaryThrough524288

/-!
Finite interval F63 in the finite Goldbach coverage series, extending
the separate-block record from F62 (right end `4 * 10^18 + 15990784`)
through `4 * 10^18 + 16252928`. The generic
bitmap lemmas are reused from the verified module
`Conjectures.Goldbach.FinitePostBoundaryThrough524288` (Anders Hafreager
chain, Apache License 2.0), which is also the only community dependency:
the pre-fold F04-F36 linear dependency chain had reached the 32-module
community closure limit, so since the F37 fold the offset pool lives in
a single self-contained file (module closure 1). The packed sieve runs
through divisor 4048
over a window of width 16280000 < 4049^2, so every survivor below the
bound is prime (any composite below 16280000 has a prime factor below
4049, hence at most 4048). Of the 128 anchors, 127 are inherited unchanged from the F62 pool
(itself the union of the F04-F62 chain pools and the small F02 offsets)
and 1 are fresh. The 21 of them that lie in the F02 offset pool delegate their primality to the
`anchors_prime` theorem of that module; the remaining 107
anchors (odd offsets with `4 * 10^18 - a` prime) carry fresh local Lucas
witness chains, re-derived here from scratch, that kernel-check their
primality independently of the earlier modules. The kernel re-checks the
whole cover, so the selection only needs to be complete, not optimal.
-/
namespace PostBoundary16252928.Anchors

private theorem cert113 : Nat.Prime 3999999999999999887 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 181818181818181813] }, .lucas { root := 5, primeFactors := [2, 3, 29, 192631, 2712263549] }, .lucas { root := 3, primeFactors := [2, 3, 5, 6421] }, .lucas { root := 6, primeFactors := [2, 3, 5, 107] }, .lucas { root := 2, primeFactors := [2, 157, 4318891] }, .lucas { root := 2, primeFactors := [2, 3, 5, 19, 7577] }, .lucas { root := 3, primeFactors := [2, 947] }])

private theorem cert117 : Nat.Prime 3999999999999999883 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 19, 157, 547, 25657, 15924371] }, .lucas { root := 5, primeFactors := [2, 3, 1069] }, .lucas { root := 6, primeFactors := [2, 3, 89] }, .lucas { root := 2, primeFactors := [2, 5, 7, 11, 20681] }, .lucas { root := 3, primeFactors := [2, 5, 11, 47] }])

private theorem cert209 : Nat.Prime 3999999999999999791 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 399999999999999979] }, .lucas { root := 2, primeFactors := [2, 3, 23, 211, 239851, 6363769] }, .lucas { root := 3, primeFactors := [2, 3, 5, 13, 41] }, .lucas { root := 7, primeFactors := [2, 3, 265157] }, .lucas { root := 2, primeFactors := [2, 151, 439] }])

private theorem cert239 : Nat.Prime 3999999999999999761 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 3572939, 13994081623] }, .lucas { root := 2, primeFactors := [2, 1786469] }, .lucas { root := 2, primeFactors := [2, 31, 14407] }, .lucas { root := 19, primeFactors := [2, 3, 7] }, .lucas { root := 3, primeFactors := [2, 3, 777448979] }, .lucas { root := 2, primeFactors := [2, 73, 1301, 4093] }, .lucas { root := 2, primeFactors := [2, 5, 13] }, .lucas { root := 2, primeFactors := [2, 3, 11, 31] }])

private theorem cert309 : Nat.Prime 3999999999999999691 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 29, 41, 37379684141669] }, .lucas { root := 2, primeFactors := [2, 11, 389, 18913, 115471] }, .lucas { root := 7, primeFactors := [2, 3, 197] }, .lucas { root := 6, primeFactors := [2, 3, 5, 1283] }, .lucas { root := 2, primeFactors := [2, 641] }])

private theorem cert419 : Nat.Prime 3999999999999999581 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 13, 1997, 7703863487539] }, .lucas { root := 2, primeFactors := [2, 499] }, .lucas { root := 3, primeFactors := [2, 3, 61, 32117, 655379] }, .lucas { root := 2, primeFactors := [2, 7, 31, 37] }, .lucas { root := 2, primeFactors := [2, 327689] }, .lucas { root := 3, primeFactors := [2, 40961] }, .lucas { root := 3, primeFactors := [2, 5] }])

private theorem cert449 : Nat.Prime 3999999999999999551 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 5, 23, 2287, 124897, 12177103] }, .lucas { root := 19, primeFactors := [2, 3, 127] }, .lucas { root := 5, primeFactors := [2, 3, 1301] }, .lucas { root := 2, primeFactors := [2, 5, 13] }, .lucas { root := 29, primeFactors := [2, 3, 7, 383, 757] }])

private theorem cert491 : Nat.Prime 3999999999999999509 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 999999999999999877] }, .lucas { root := 5, primeFactors := [2, 3, 23, 1345037, 2693746273] }, .lucas { root := 3, primeFactors := [2, 7, 11, 397] }, .lucas { root := 15, primeFactors := [2, 3, 7, 4008551] }, .lucas { root := 14, primeFactors := [2, 5, 7, 13, 881] }])

private theorem cert503 : Nat.Prime 3999999999999999497 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 883, 566251415628539] }, .lucas { root := 2, primeFactors := [2, 241, 401, 2929664509] }, .lucas { root := 6, primeFactors := [2, 3, 244138709] }, .lucas { root := 2, primeFactors := [2, 11, 5548607] }, .lucas { root := 5, primeFactors := [2, 7, 251, 1579] }, .lucas { root := 3, primeFactors := [2, 3, 263] }])

private theorem cert509 : Nat.Prime 3999999999999999491 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 11, 36363636363636359] }, .lucas { root := 7, primeFactors := [2, 7, 2597402597402597] }, .lucas { root := 2, primeFactors := [2, 649350649350649] }, .lucas { root := 17, primeFactors := [2, 3, 7, 593, 724223803] }, .lucas { root := 7, primeFactors := [2, 3, 43, 73, 38453] }, .lucas { root := 2, primeFactors := [2, 9613] }, .lucas { root := 2, primeFactors := [2, 3, 89] }])

private theorem cert651 : Nat.Prime 3999999999999999349 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 31, 61, 283, 491, 5220511] }, .lucas { root := 6, primeFactors := [2, 3, 5, 174017] }, .lucas { root := 3, primeFactors := [2, 2719] }, .lucas { root := 3, primeFactors := [2, 3, 151] }])

private theorem cert699 : Nat.Prime 3999999999999999301 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 5, 367, 10979, 3309099967] }, .lucas { root := 2, primeFactors := [2, 11, 499] }, .lucas { root := 3, primeFactors := [2, 3, 101, 202243] }, .lucas { root := 2, primeFactors := [2, 3, 37, 911] }])

private theorem cert701 : Nat.Prime 3999999999999999299 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 139, 79147, 259643, 700171] }, .lucas { root := 2, primeFactors := [2, 3, 4397] }, .lucas { root := 2, primeFactors := [2, 7, 157] }, .lucas { root := 2, primeFactors := [2, 131, 991] }, .lucas { root := 3, primeFactors := [2, 3, 5, 23339] }, .lucas { root := 2, primeFactors := [2, 7, 1667] }, .lucas { root := 2, primeFactors := [2, 7, 17] }])

private theorem cert777 : Nat.Prime 3999999999999999223 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 131, 579613, 2926699093] }, .lucas { root := 2, primeFactors := [2, 3, 11, 4391] }, .lucas { root := 14, primeFactors := [2, 5, 439] }, .lucas { root := 2, primeFactors := [2, 3, 67, 193, 6287] }, .lucas { root := 7, primeFactors := [2, 7, 449] }])

private theorem cert989 : Nat.Prime 3999999999999999011 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 89, 103, 347, 125748636649] }, .lucas { root := 17, primeFactors := [2, 3, 5239526527] }, .lucas { root := 3, primeFactors := [2, 3, 13, 19, 392827] }, .lucas { root := 2, primeFactors := [2, 3, 7, 47, 199] }])

private theorem cert1059 : Nat.Prime 3999999999999998941 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 11, 157, 991, 38953164857] }, .lucas { root := 3, primeFactors := [2, 1669, 2917403] }, .lucas { root := 2, primeFactors := [2, 3, 139] }, .lucas { root := 2, primeFactors := [2, 691, 2111] }, .lucas { root := 7, primeFactors := [2, 5, 211] }])

private theorem cert1133 : Nat.Prime 3999999999999998867 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 43, 17026637, 2731697863] }, .lucas { root := 2, primeFactors := [2, 11, 127, 277] }, .lucas { root := 3, primeFactors := [2, 3, 29, 977, 16069] }, .lucas { root := 2, primeFactors := [2, 3, 13, 103] }])

private theorem cert1167 : Nat.Prime 3999999999999998833 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 89, 5889811, 158974471] }, .lucas { root := 2, primeFactors := [2, 3, 5, 19, 10333] }, .lucas { root := 5, primeFactors := [2, 3, 7, 41] }, .lucas { root := 3, primeFactors := [2, 3, 5, 89, 223] }])

private theorem cert1193 : Nat.Prime 3999999999999998807 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 4330853, 65971827193] }, .lucas { root := 2, primeFactors := [2, 17, 63689] }, .lucas { root := 3, primeFactors := [2, 19, 419] }, .lucas { root := 5, primeFactors := [2, 3, 2748826133] }, .lucas { root := 3, primeFactors := [2, 13, 29, 53, 163, 211] }])

private theorem cert1197 : Nat.Prime 3999999999999998803 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 229, 8147, 8429, 42393521] }, .lucas { root := 2, primeFactors := [2, 4073] }, .lucas { root := 3, primeFactors := [2, 509] }, .lucas { root := 2, primeFactors := [2, 7, 43] }, .lucas { root := 3, primeFactors := [2, 5, 13, 40763] }, .lucas { root := 2, primeFactors := [2, 89, 229] }])

private theorem cert1223 : Nat.Prime 3999999999999998777 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 499999999999999847] }, .lucas { root := 5, primeFactors := [2, 23, 179, 60723828030119] }, .lucas { root := 11, primeFactors := [2, 11, 17417, 158475857] }, .lucas { root := 3, primeFactors := [2, 7, 311] }, .lucas { root := 3, primeFactors := [2, 7, 11, 307, 419] }])

private theorem cert1251 : Nat.Prime 3999999999999998749 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 13, 13331, 1923413520443] }, .lucas { root := 2, primeFactors := [2, 5, 31, 43] }, .lucas { root := 2, primeFactors := [2, 353, 811, 3359287] }, .lucas { root := 5, primeFactors := [2, 3, 7, 8887] }, .lucas { root := 3, primeFactors := [2, 3, 1481] }, .lucas { root := 3, primeFactors := [2, 5, 37] }])

private theorem cert1289 : Nat.Prime 3999999999999998711 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 5, 271, 439, 1128641, 2978999] }, .lucas { root := 3, primeFactors := [2, 5, 3527] }, .lucas { root := 5, primeFactors := [2, 41, 43] }, .lucas { root := 7, primeFactors := [2, 11, 135409] }, .lucas { root := 11, primeFactors := [2, 3, 7, 13, 31] }])

private theorem cert1311 : Nat.Prime 3999999999999998689 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 1193, 34925956971221] }, .lucas { root := 3, primeFactors := [2, 149] }, .lucas { root := 2, primeFactors := [2, 5, 7, 149, 479, 3495413] }, .lucas { root := 2, primeFactors := [2, 109, 8017] }, .lucas { root := 5, primeFactors := [2, 3, 167] }])

private theorem cert1367 : Nat.Prime 3999999999999998633 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 45454545454545439] }, .lucas { root := 3, primeFactors := [2, 3, 71, 163, 654606202001] }, .lucas { root := 3, primeFactors := [2, 5, 19, 3343, 5153] }, .lucas { root := 5, primeFactors := [2, 3, 557] }, .lucas { root := 5, primeFactors := [2, 7, 23] }])

private theorem cert1443 : Nat.Prime 3999999999999998557 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 83, 12048193, 111111109] }, .lucas { root := 7, primeFactors := [2, 3, 13, 1609] }, .lucas { root := 7, primeFactors := [2, 3, 67] }, .lucas { root := 2, primeFactors := [2, 3, 53, 174703] }, .lucas { root := 3, primeFactors := [2, 3, 11, 2647] }, .lucas { root := 3, primeFactors := [2, 3, 7] }])

private theorem cert1451 : Nat.Prime 3999999999999998549 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 999999999999999637] }, .lucas { root := 2, primeFactors := [2, 3, 11, 71, 163, 654606202001] }, .lucas { root := 3, primeFactors := [2, 5, 19, 3343, 5153] }, .lucas { root := 5, primeFactors := [2, 3, 557] }, .lucas { root := 5, primeFactors := [2, 7, 23] }])

private theorem cert1461 : Nat.Prime 3999999999999998539 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 23, 1073537305421363] }, .lucas { root := 2, primeFactors := [2, 199, 2697329913119] }, .lucas { root := 7, primeFactors := [2, 1348664956559] }, .lucas { root := 7, primeFactors := [2, 569, 1185118591] }, .lucas { root := 3, primeFactors := [2, 3, 5, 39503953] }, .lucas { root := 5, primeFactors := [2, 3, 274333] }, .lucas { root := 2, primeFactors := [2, 3, 22861] }, .lucas { root := 2, primeFactors := [2, 3, 5, 127] }])

private theorem cert1503 : Nat.Prime 3999999999999998497 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 41666666666666651] }, .lucas { root := 2, primeFactors := [2, 5, 7, 19, 23, 739, 1187, 310559] }, .lucas { root := 2, primeFactors := [2, 593] }, .lucas { root := 7, primeFactors := [2, 31, 5009] }, .lucas { root := 3, primeFactors := [2, 313] }])

private theorem cert1541 : Nat.Prime 3999999999999998459 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 821, 6043831, 403064479] }, .lucas { root := 3, primeFactors := [2, 3, 5, 13, 15497] }, .lucas { root := 3, primeFactors := [2, 13, 149] }, .lucas { root := 3, primeFactors := [2, 3, 79, 94483] }, .lucas { root := 2, primeFactors := [2, 3, 29, 181] }])

private theorem cert1721 : Nat.Prime 3999999999999998279 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 481758007, 4151461877] }, .lucas { root := 3, primeFactors := [2, 3, 67, 1198403] }, .lucas { root := 2, primeFactors := [2, 223, 2687] }, .lucas { root := 5, primeFactors := [2, 17, 79] }, .lucas { root := 2, primeFactors := [2, 1037865469] }, .lucas { root := 2, primeFactors := [2, 3, 47, 61, 97, 311] }])

private theorem cert1793 : Nat.Prime 3999999999999998207 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 17, 36085319, 3260247161] }, .lucas { root := 7, primeFactors := [2, 827, 21817] }, .lucas { root := 7, primeFactors := [2, 3, 101] }, .lucas { root := 3, primeFactors := [2, 5, 73, 1116523] }, .lucas { root := 2, primeFactors := [2, 3, 11, 5639] }, .lucas { root := 7, primeFactors := [2, 2819] }, .lucas { root := 2, primeFactors := [2, 1409] }, .lucas { root := 3, primeFactors := [2, 11] }])

private theorem cert1823 : Nat.Prime 3999999999999998177 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 13, 564437, 2433622129] }, .lucas { root := 2, primeFactors := [2, 73, 1933] }, .lucas { root := 5, primeFactors := [2, 3, 7, 23] }, .lucas { root := 41, primeFactors := [2, 3, 7, 71, 102013] }, .lucas { root := 5, primeFactors := [2, 3, 8501] }, .lucas { root := 7, primeFactors := [2, 5, 17] }])

private theorem cert1829 : Nat.Prime 3999999999999998171 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 11, 23, 31, 337, 157479667] }, .lucas { root := 5, primeFactors := [2, 3, 23, 263, 4339] }, .lucas { root := 10, primeFactors := [2, 3, 241] }])

private theorem cert1857 : Nat.Prime 3999999999999998143 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 2953, 7102591, 10595153] }, .lucas { root := 13, primeFactors := [2, 3, 41] }, .lucas { root := 3, primeFactors := [2, 3, 5, 11, 21523] }, .lucas { root := 2, primeFactors := [2, 3, 17, 211] }, .lucas { root := 3, primeFactors := [2, 191, 3467] }, .lucas { root := 2, primeFactors := [2, 1733] }, .lucas { root := 2, primeFactors := [2, 433] }])

private theorem cert1877 : Nat.Prime 3999999999999998123 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 307, 6514657980456023] }, .lucas { root := 5, primeFactors := [2, 5197, 188527, 3324569] }, .lucas { root := 7, primeFactors := [2, 3, 433] }, .lucas { root := 3, primeFactors := [2, 3, 13, 2417] }, .lucas { root := 3, primeFactors := [2, 151] }, .lucas { root := 6, primeFactors := [2, 13, 2459] }, .lucas { root := 2, primeFactors := [2, 1229] }, .lucas { root := 2, primeFactors := [2, 307] }])

private theorem cert1893 : Nat.Prime 3999999999999998107 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 10582010582010577] }, .lucas { root := 7, primeFactors := [2, 3, 220458553791887] }, .lucas { root := 5, primeFactors := [2, 61, 1807037326163] }, .lucas { root := 2, primeFactors := [2, 115399, 7829519] }, .lucas { root := 3, primeFactors := [2, 3, 2137] }, .lucas { root := 10, primeFactors := [2, 3, 89] }, .lucas { root := 11, primeFactors := [2, 1583, 2473] }, .lucas { root := 5, primeFactors := [2, 7, 113] }, .lucas { root := 5, primeFactors := [2, 3, 103] }])

private theorem cert2007 : Nat.Prime 3999999999999997993 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 1783, 388823, 240406087] }, .lucas { root := 10, primeFactors := [2, 3, 11] }, .lucas { root := 5, primeFactors := [2, 7, 27773] }, .lucas { root := 2, primeFactors := [2, 53, 131] }, .lucas { root := 3, primeFactors := [2, 3, 40067681] }, .lucas { root := 3, primeFactors := [2, 5, 250423] }, .lucas { root := 21, primeFactors := [2, 3, 41737] }, .lucas { root := 5, primeFactors := [2, 3, 37, 47] }])

private theorem cert2157 : Nat.Prime 3999999999999997843 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 3118387, 213785738161] }, .lucas { root := 2, primeFactors := [2, 3, 23, 59, 383] }, .lucas { root := 13, primeFactors := [2, 3, 5, 890773909] }, .lucas { root := 6, primeFactors := [2, 3, 74231159] }, .lucas { root := 7, primeFactors := [2, 43, 863153] }, .lucas { root := 3, primeFactors := [2, 73, 739] }])

private theorem cert2273 : Nat.Prime 3999999999999997727 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 83, 9370843, 2571421327] }, .lucas { root := 2, primeFactors := [2, 3, 13, 17, 37, 191] }, .lucas { root := 5, primeFactors := [2, 3, 17, 139, 293, 619] }])

private theorem cert2297 : Nat.Prime 3999999999999997703 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 37, 73, 181, 4090975104371] }, .lucas { root := 10, primeFactors := [2, 5, 7, 11, 5312954681] }, .lucas { root := 3, primeFactors := [2, 5, 11, 89, 211, 643] }])

private theorem cert2397 : Nat.Prime 3999999999999997603 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 19, 29, 113, 509869934729] }, .lucas { root := 15, primeFactors := [2, 7, 11, 431, 274349] }, .lucas { root := 2, primeFactors := [2, 107, 641] }])

private theorem cert2453 : Nat.Prime 3999999999999997547 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 5087, 3640471, 15428107] }, .lucas { root := 5, primeFactors := [2, 2543] }, .lucas { root := 5, primeFactors := [2, 31, 41] }, .lucas { root := 3, primeFactors := [2, 3, 5, 121349] }, .lucas { root := 2, primeFactors := [2, 23, 1319] }, .lucas { root := 13, primeFactors := [2, 659] }, .lucas { root := 3, primeFactors := [2, 3, 263, 3259] }, .lucas { root := 3, primeFactors := [2, 3, 181] }])

private theorem cert2459 : Nat.Prime 3999999999999997541 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 173, 283159, 4082756911] }, .lucas { root := 7, primeFactors := [2, 3, 15731] }, .lucas { root := 2, primeFactors := [2, 5, 11, 13] }, .lucas { root := 6, primeFactors := [2, 3, 5, 23, 5917039] }, .lucas { root := 3, primeFactors := [2, 3, 41, 67, 359] }])

private theorem cert2673 : Nat.Prime 3999999999999997327 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 666666666666666221] }, .lucas { root := 7, primeFactors := [2, 5, 59, 1013729, 557320301] }, .lucas { root := 3, primeFactors := [2, 79, 401] }, .lucas { root := 3, primeFactors := [2, 5, 389, 14327] }, .lucas { root := 5, primeFactors := [2, 13, 19, 29] }])

private theorem cert2693 : Nat.Prime 3999999999999997307 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17625371, 113472788743] }, .lucas { root := 7, primeFactors := [2, 5, 7, 251791] }, .lucas { root := 3, primeFactors := [2, 3, 5, 7, 11, 109] }, .lucas { root := 3, primeFactors := [2, 3, 17, 53, 379, 18461] }, .lucas { root := 2, primeFactors := [2, 5, 13, 71] }])

private theorem cert3041 : Nat.Prime 3999999999999996959 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 991, 789391, 365229737] }, .lucas { root := 3, primeFactors := [2, 3, 5, 7, 179] }, .lucas { root := 3, primeFactors := [2, 101, 452017] }, .lucas { root := 5, primeFactors := [2, 3, 43, 73] }])

private theorem cert3159 : Nat.Prime 3999999999999996841 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 71, 587, 799801649191] }, .lucas { root := 6, primeFactors := [2, 3, 5, 443, 1697, 11821] }, .lucas { root := 3, primeFactors := [2, 53] }, .lucas { root := 2, primeFactors := [2, 3, 5, 197] }])

private theorem cert3281 : Nat.Prime 3999999999999996719 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 11, 4714351, 38566959019] }, .lucas { root := 3, primeFactors := [2, 3, 5, 53, 593] }, .lucas { root := 2, primeFactors := [2, 3, 7, 67, 13705387] }, .lucas { root := 3, primeFactors := [2, 3, 67, 103, 331] }])

private theorem cert3351 : Nat.Prime 3999999999999996649 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 114553, 362743, 445657] }, .lucas { root := 7, primeFactors := [2, 3, 37, 43] }, .lucas { root := 6, primeFactors := [2, 3, 60457] }, .lucas { root := 13, primeFactors := [2, 3, 11, 229] }, .lucas { root := 10, primeFactors := [2, 3, 31, 599] }])

private theorem cert3369 : Nat.Prime 3999999999999996631 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 5, 11, 43, 3041, 30898679599] }, .lucas { root := 3, primeFactors := [2, 5, 19] }, .lucas { root := 3, primeFactors := [2, 3, 14389, 119299] }, .lucas { root := 2, primeFactors := [2, 3, 11, 109] }, .lucas { root := 2, primeFactors := [2, 3, 59, 337] }])

private theorem cert3489 : Nat.Prime 3999999999999996511 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 7, 47, 146407, 2768095039] }, .lucas { root := 5, primeFactors := [2, 3, 13, 1877] }, .lucas { root := 2, primeFactors := [2, 7, 67] }, .lucas { root := 3, primeFactors := [2, 3, 647, 713059] }, .lucas { root := 2, primeFactors := [2, 3, 118843] }, .lucas { root := 2, primeFactors := [2, 3, 29, 683] }])

private theorem cert3543 : Nat.Prime 3999999999999996457 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 166666666666666519] }, .lucas { root := 3, primeFactors := [2, 3, 11, 6133, 462119341] }, .lucas { root := 5, primeFactors := [2, 3, 7, 73] }, .lucas { root := 2, primeFactors := [2, 3, 5, 7701989] }, .lucas { root := 10, primeFactors := [2, 7, 43, 6397] }, .lucas { root := 2, primeFactors := [2, 3, 13, 41] }])

private theorem cert3669 : Nat.Prime 3999999999999996331 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 13, 23, 3581, 124526914469] }, .lucas { root := 2, primeFactors := [2, 5, 179] }, .lucas { root := 2, primeFactors := [2, 11, 2830157147] }, .lucas { root := 2, primeFactors := [2, 79, 2417, 7411] }, .lucas { root := 3, primeFactors := [2, 151] }, .lucas { root := 2, primeFactors := [2, 3, 5, 13, 19] }])

private theorem cert3677 : Nat.Prime 3999999999999996323 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 47, 1674949, 2309605817] }, .lucas { root := 2, primeFactors := [2, 3, 11, 12689] }, .lucas { root := 3, primeFactors := [2, 13, 61] }, .lucas { root := 3, primeFactors := [2, 7, 5399, 7639] }, .lucas { root := 7, primeFactors := [2, 2699] }, .lucas { root := 2, primeFactors := [2, 19, 71] }, .lucas { root := 7, primeFactors := [2, 3, 19, 67] }])

private theorem cert3881 : Nat.Prime 3999999999999996119 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 887, 1410859, 228309889] }, .lucas { root := 2, primeFactors := [2, 3, 2903] }, .lucas { root := 5, primeFactors := [2, 1451] }, .lucas { root := 2, primeFactors := [2, 5, 29] }, .lucas { root := 7, primeFactors := [2, 3, 457, 1301] }, .lucas { root := 2, primeFactors := [2, 5, 13] }])

private theorem cert3933 : Nat.Prime 3999999999999996067 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 83, 6607, 1215699790231] }, .lucas { root := 3, primeFactors := [2, 3, 367] }, .lucas { root := 6, primeFactors := [2, 3, 5, 13507775447] }, .lucas { root := 5, primeFactors := [2, 11, 5351, 114743] }, .lucas { root := 11, primeFactors := [2, 5, 107] }, .lucas { root := 5, primeFactors := [2, 103, 557] }])

private theorem cert3983 : Nat.Prime 3999999999999996017 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 53, 4716981132075467] }, .lucas { root := 2, primeFactors := [2, 43, 181, 303031037651] }, .lucas { root := 2, primeFactors := [2, 5, 11, 509, 1082447] }, .lucas { root := 5, primeFactors := [2, 373, 1451] }, .lucas { root := 2, primeFactors := [2, 5, 29] }])

private theorem cert4049 : Nat.Prime 3999999999999995951 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 7, 73, 1124993, 139161553] }, .lucas { root := 3, primeFactors := [2, 11, 17, 47] }, .lucas { root := 7, primeFactors := [2, 3, 2899199] }, .lucas { root := 7, primeFactors := [2, 1449599] }, .lucas { root := 7, primeFactors := [2, 23, 31513] }, .lucas { root := 7, primeFactors := [2, 3, 13, 101] }])

private theorem cert4179 : Nat.Prime 3999999999999995821 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 109, 203873598369011] }, .lucas { root := 2, primeFactors := [2, 5, 29, 1481, 7193, 65993] }, .lucas { root := 3, primeFactors := [2, 5, 37] }, .lucas { root := 3, primeFactors := [2, 29, 31] }, .lucas { root := 3, primeFactors := [2, 73, 113] }])

private theorem cert4221 : Nat.Prime 3999999999999995779 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 19, 23, 37, 41231162512627] }, .lucas { root := 2, primeFactors := [2, 3, 97, 25561, 2771563] }, .lucas { root := 11, primeFactors := [2, 3, 5, 71] }, .lucas { root := 3, primeFactors := [2, 3, 607, 761] }])

private theorem cert4443 : Nat.Prime 3999999999999995557 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 37, 751, 11996017322249] }, .lucas { root := 3, primeFactors := [2, 163, 9199399787] }, .lucas { root := 2, primeFactors := [2, 83, 55418071] }, .lucas { root := 3, primeFactors := [2, 3, 5, 197, 9377] }, .lucas { root := 3, primeFactors := [2, 293] }])

private theorem cert4551 : Nat.Prime 3999999999999995449 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 7703, 21799, 992549741] }, .lucas { root := 5, primeFactors := [2, 3851] }, .lucas { root := 2, primeFactors := [2, 5, 7, 11] }, .lucas { root := 7, primeFactors := [2, 3, 7, 173] }, .lucas { root := 2, primeFactors := [2, 5, 7, 13, 19, 28703] }, .lucas { root := 5, primeFactors := [2, 113, 127] }])

private theorem cert4557 : Nat.Prime 3999999999999995443 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 31, 174631, 3731743339] }, .lucas { root := 6, primeFactors := [2, 3, 5, 5821] }, .lucas { root := 6, primeFactors := [2, 3, 5, 97] }, .lucas { root := 2, primeFactors := [2, 3, 17, 977, 37447] }, .lucas { root := 3, primeFactors := [2, 3, 79] }])

private theorem cert4563 : Nat.Prime 3999999999999995437 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 19, 17543859649122787] }, .lucas { root := 2, primeFactors := [2, 3, 7, 59672992003819] }, .lucas { root := 3, primeFactors := [2, 3, 29, 53, 19891, 325309] }, .lucas { root := 2, primeFactors := [2, 3, 5, 13, 17] }, .lucas { root := 2, primeFactors := [2, 3, 27109] }, .lucas { root := 7, primeFactors := [2, 3, 251] }])

private theorem cert4781 : Nat.Prime 3999999999999995219 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 2670053, 749048801653] }, .lucas { root := 2, primeFactors := [2, 7, 11, 8669] }, .lucas { root := 2, primeFactors := [2, 11, 197] }, .lucas { root := 2, primeFactors := [2, 3, 94573, 220009] }, .lucas { root := 2, primeFactors := [2, 3, 37, 71] }, .lucas { root := 7, primeFactors := [2, 3, 89, 103] }])

private theorem cert4949 : Nat.Prime 3999999999999995051 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 29, 26863409, 102690641] }, .lucas { root := 3, primeFactors := [2, 11, 13, 59, 199] }, .lucas { root := 3, primeFactors := [2, 5, 13, 293, 337] }])

private theorem cert5103 : Nat.Prime 3999999999999994897 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 367, 227066303360581] }, .lucas { root := 2, primeFactors := [2, 3, 5, 43, 88010195101] }, .lucas { root := 2, primeFactors := [2, 3, 5, 17, 17256901] }, .lucas { root := 10, primeFactors := [2, 3, 5, 23, 41, 61] }])

private theorem cert5259 : Nat.Prime 3999999999999994741 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 5, 2441, 2497513, 3645121] }, .lucas { root := 6, primeFactors := [2, 5, 61] }, .lucas { root := 5, primeFactors := [2, 3, 19, 5477] }, .lucas { root := 2, primeFactors := [2, 37] }, .lucas { root := 11, primeFactors := [2, 3, 5, 3797] }, .lucas { root := 2, primeFactors := [2, 13, 73] }])

private theorem cert5367 : Nat.Prime 3999999999999994633 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 163, 233, 1462796691739] }, .lucas { root := 2, primeFactors := [2, 3, 11213, 21742571] }, .lucas { root := 2, primeFactors := [2, 2803] }, .lucas { root := 2, primeFactors := [2, 3, 467] }, .lucas { root := 6, primeFactors := [2, 5, 163, 13339] }, .lucas { root := 2, primeFactors := [2, 3, 13, 19] }])

private theorem cert5771 : Nat.Prime 3999999999999994229 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 7, 17, 107, 19447, 576924001] }, .lucas { root := 3, primeFactors := [2, 3, 7, 463] }, .lucas { root := 14, primeFactors := [2, 3, 5, 131, 367] }])

private theorem cert5859 : Nat.Prime 3999999999999994141 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 31, 2150537634408599] }, .lucas { root := 7, primeFactors := [2, 47, 463, 49412656459] }, .lucas { root := 3, primeFactors := [2, 3, 11, 1061, 235211] }, .lucas { root := 2, primeFactors := [2, 5, 53] }, .lucas { root := 2, primeFactors := [2, 5, 43, 547] }])

private theorem cert6041 : Nat.Prime 3999999999999993959 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 1999999999999996979] }, .lucas { root := 2, primeFactors := [2, 17, 409, 143822810297713] }, .lucas { root := 10, primeFactors := [2, 3, 7, 13, 2239, 14705881] }, .lucas { root := 3, primeFactors := [2, 3, 373] }, .lucas { root := 13, primeFactors := [2, 3, 5, 7, 41, 61] }])

private theorem cert6221 : Nat.Prime 3999999999999993779 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1033, 1873, 35801, 28873321] }, .lucas { root := 5, primeFactors := [2, 3, 43] }, .lucas { root := 10, primeFactors := [2, 3, 13] }, .lucas { root := 3, primeFactors := [2, 5, 179] }, .lucas { root := 41, primeFactors := [2, 3, 5, 7, 37, 929] }])

private theorem cert6567 : Nat.Prime 3999999999999993433 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 23, 71, 73847, 1382068943] }, .lucas { root := 5, primeFactors := [2, 36923] }, .lucas { root := 2, primeFactors := [2, 18461] }, .lucas { root := 2, primeFactors := [2, 5, 13, 71] }, .lucas { root := 5, primeFactors := [2, 23, 30044977] }, .lucas { root := 5, primeFactors := [2, 3, 13, 89, 541] }])

private theorem cert6587 : Nat.Prime 3999999999999993413 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 37861, 1553670780269] }, .lucas { root := 2, primeFactors := [2, 3, 5, 631] }, .lucas { root := 2, primeFactors := [2, 29, 947, 3037, 4657] }, .lucas { root := 2, primeFactors := [2, 3, 11, 23] }, .lucas { root := 15, primeFactors := [2, 3, 97] }])

private theorem cert7371 : Nat.Prime 3999999999999992629 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 34843, 9566723110333] }, .lucas { root := 2, primeFactors := [2, 3, 5807] }, .lucas { root := 5, primeFactors := [2, 2903] }, .lucas { root := 5, primeFactors := [2, 1451] }, .lucas { root := 2, primeFactors := [2, 5, 29] }, .lucas { root := 5, primeFactors := [2, 3, 7109, 112143329] }, .lucas { root := 2, primeFactors := [2, 1777] }, .lucas { root := 5, primeFactors := [2, 3, 37] }, .lucas { root := 3, primeFactors := [2, 11, 318589] }, .lucas { root := 2, primeFactors := [2, 3, 139, 191] }])

private theorem cert7881 : Nat.Prime 3999999999999992119 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 13, 5639, 481469, 18888391] }, .lucas { root := 7, primeFactors := [2, 2819] }, .lucas { root := 2, primeFactors := [2, 1409] }, .lucas { root := 3, primeFactors := [2, 11] }, .lucas { root := 2, primeFactors := [2, 13, 47, 197] }, .lucas { root := 3, primeFactors := [2, 3, 5, 2591] }, .lucas { root := 7, primeFactors := [2, 5, 7, 37] }])

private theorem cert8087 : Nat.Prime 3999999999999991913 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 467, 1459, 733834003813] }, .lucas { root := 3, primeFactors := [2, 3] }, .lucas { root := 2, primeFactors := [2, 3, 7, 13, 672009161] }, .lucas { root := 6, primeFactors := [2, 5, 43, 390703] }, .lucas { root := 3, primeFactors := [2, 3, 13, 5009] }, .lucas { root := 3, primeFactors := [2, 313] }])

private theorem cert8319 : Nat.Prime 3999999999999991681 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 5, 7, 11, 593, 724223803] }, .lucas { root := 7, primeFactors := [2, 3, 43, 73, 38453] }, .lucas { root := 2, primeFactors := [2, 9613] }, .lucas { root := 2, primeFactors := [2, 3, 89] }])

private theorem cert8501 : Nat.Prime 3999999999999991499 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 14911891, 19160164577] }, .lucas { root := 2, primeFactors := [2, 3, 5, 7, 17, 4177] }, .lucas { root := 5, primeFactors := [2, 3, 29] }, .lucas { root := 3, primeFactors := [2, 7, 907, 94307] }, .lucas { root := 2, primeFactors := [2, 61, 773] }])

private theorem cert8651 : Nat.Prime 3999999999999991349 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 999999999999997837] }, .lucas { root := 2, primeFactors := [2, 3, 7, 659, 18064889081581] }, .lucas { root := 2, primeFactors := [2, 3, 5, 11, 46817, 53149] }, .lucas { root := 3, primeFactors := [2, 7, 11, 19] }, .lucas { root := 6, primeFactors := [2, 3, 43, 103] }])

private theorem cert8787 : Nat.Prime 3999999999999991213 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 43, 257, 313, 1297, 1693, 14629] }, .lucas { root := 10, primeFactors := [2, 3] }, .lucas { root := 2, primeFactors := [2, 3, 47] }, .lucas { root := 2, primeFactors := [2, 3, 23, 53] }])

private theorem cert8853 : Nat.Prime 3999999999999991147 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 251, 563, 571, 8262101317] }, .lucas { root := 11, primeFactors := [2, 3, 7, 6121, 16069] }, .lucas { root := 7, primeFactors := [2, 3, 5, 17] }, .lucas { root := 2, primeFactors := [2, 3, 13, 103] }])

private theorem cert9033 : Nat.Prime 3999999999999990967 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 67, 173, 8216555537753] }, .lucas { root := 3, primeFactors := [2, 1759, 20983, 27827] }, .lucas { root := 6, primeFactors := [2, 3, 293] }, .lucas { root := 3, primeFactors := [2, 3, 13, 269] }, .lucas { root := 2, primeFactors := [2, 13913] }, .lucas { root := 3, primeFactors := [2, 37, 47] }])

private theorem cert9099 : Nat.Prime 3999999999999990901 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 397, 577, 8849, 6577763] }, .lucas { root := 3, primeFactors := [2, 7, 79] }, .lucas { root := 2, primeFactors := [2, 19, 173099] }, .lucas { root := 2, primeFactors := [2, 23, 53, 71] }])

private theorem cert9197 : Nat.Prime 3999999999999990803 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 151, 88069703, 150392617] }, .lucas { root := 7, primeFactors := [2, 7, 6290693] }, .lucas { root := 2, primeFactors := [2, 491, 3203] }, .lucas { root := 2, primeFactors := [2, 1601] }, .lucas { root := 3, primeFactors := [2, 5] }, .lucas { root := 10, primeFactors := [2, 3, 11, 79, 7211] }, .lucas { root := 2, primeFactors := [2, 5, 7, 103] }])

private theorem cert9249 : Nat.Prime 3999999999999990751 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 5333333333333321] }, .lucas { root := 3, primeFactors := [2, 5, 7, 952381, 19999999] }, .lucas { root := 6, primeFactors := [2, 3, 5, 11, 13, 37] }, .lucas { root := 3, primeFactors := [2, 3, 239, 4649] }, .lucas { root := 3, primeFactors := [2, 7, 83] }])

private theorem cert9413 : Nat.Prime 3999999999999990587 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 313, 7193, 117331, 7571167] }, .lucas { root := 3, primeFactors := [2, 29, 31] }, .lucas { root := 3, primeFactors := [2, 3, 5, 3911] }, .lucas { root := 13, primeFactors := [2, 5, 17, 23] }, .lucas { root := 3, primeFactors := [2, 3, 1261861] }, .lucas { root := 2, primeFactors := [2, 3, 5, 21031] }, .lucas { root := 12, primeFactors := [2, 3, 5, 701] }])

private theorem cert9707 : Nat.Prime 3999999999999990293 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 53, 283, 616073, 108219499] }, .lucas { root := 3, primeFactors := [2, 53, 1453] }, .lucas { root := 2, primeFactors := [2, 3, 11] }, .lucas { root := 2, primeFactors := [2, 3, 18036583] }, .lucas { root := 5, primeFactors := [2, 3, 367, 8191] }, .lucas { root := 17, primeFactors := [2, 3, 5, 7, 13] }])

private theorem cert10467 : Nat.Prime 3999999999999989533 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 59, 739, 7645084592861] }, .lucas { root := 10, primeFactors := [2, 5, 11, 13, 101, 401, 5077] }, .lucas { root := 2, primeFactors := [2, 3, 47] }])

private theorem cert10997 : Nat.Prime 3999999999999989003 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 153098117, 13063517953] }, .lucas { root := 2, primeFactors := [2, 4409, 8681] }, .lucas { root := 3, primeFactors := [2, 19, 29] }, .lucas { root := 15, primeFactors := [2, 5, 7, 31] }, .lucas { root := 5, primeFactors := [2, 3, 61, 278849] }, .lucas { root := 3, primeFactors := [2, 4357] }, .lucas { root := 2, primeFactors := [2, 3, 11] }])

private theorem cert11003 : Nat.Prime 3999999999999988997 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 79, 919, 50377, 24856067] }, .lucas { root := 5, primeFactors := [2, 3, 2099] }, .lucas { root := 2, primeFactors := [2, 1049] }, .lucas { root := 3, primeFactors := [2, 131] }, .lucas { root := 5, primeFactors := [2, 19, 654107] }, .lucas { root := 2, primeFactors := [2, 251, 1303] }, .lucas { root := 6, primeFactors := [2, 3, 7, 31] }])

private theorem cert11619 : Nat.Prime 3999999999999988381 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 11, 17, 29, 2083, 5901737197] }, .lucas { root := 2, primeFactors := [2, 3, 347] }, .lucas { root := 7, primeFactors := [2, 3, 53, 59, 157279] }, .lucas { root := 3, primeFactors := [2, 3, 11, 2383] }, .lucas { root := 5, primeFactors := [2, 3, 397] }])

private theorem cert12971 : Nat.Prime 3999999999999987029 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 999999999999996757] }, .lucas { root := 6, primeFactors := [2, 3, 19213, 4337341036451] }, .lucas { root := 5, primeFactors := [2, 3, 1601] }, .lucas { root := 3, primeFactors := [2, 5] }, .lucas { root := 2, primeFactors := [2, 5, 103, 1549, 543707] }, .lucas { root := 2, primeFactors := [2, 3, 43] }, .lucas { root := 2, primeFactors := [2, 271853] }, .lucas { root := 3, primeFactors := [2, 7, 19, 73] }])

private theorem cert13151 : Nat.Prime 3999999999999986849 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 19, 1063, 6189037975937] }, .lucas { root := 3, primeFactors := [2, 3, 59] }, .lucas { root := 3, primeFactors := [2, 17, 443, 6420377] }, .lucas { root := 3, primeFactors := [2, 173, 4639] }, .lucas { root := 3, primeFactors := [2, 3, 773] }])

private theorem cert13263 : Nat.Prime 3999999999999986737 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 13, 6410256410256389] }, .lucas { root := 2, primeFactors := [2, 643, 2492323643179] }, .lucas { root := 3, primeFactors := [2, 3, 138462424621] }, .lucas { root := 7, primeFactors := [2, 3, 5, 13, 89, 739, 2699] }, .lucas { root := 2, primeFactors := [2, 19, 71] }])

private theorem cert13383 : Nat.Prime 3999999999999986617 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 71, 24439, 96052123261] }, .lucas { root := 6, primeFactors := [2, 3, 4073] }, .lucas { root := 3, primeFactors := [2, 509] }, .lucas { root := 2, primeFactors := [2, 3, 5, 67, 89, 109, 821] }])

private theorem cert13431 : Nat.Prime 3999999999999986569 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 43, 11503, 112317627061] }, .lucas { root := 3, primeFactors := [2, 3, 71] }, .lucas { root := 6, primeFactors := [2, 3, 5, 31, 20128607] }, .lucas { root := 5, primeFactors := [2, 1847, 5449] }, .lucas { root := 5, primeFactors := [2, 13, 71] }, .lucas { root := 7, primeFactors := [2, 3, 227] }])

private theorem cert14477 : Nat.Prime 3999999999999985523 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 31, 53, 179, 331, 20545248923] }, .lucas { root := 5, primeFactors := [2, 11, 59, 233, 67933] }, .lucas { root := 2, primeFactors := [2, 3, 17, 37] }])

private theorem cert14597 : Nat.Prime 3999999999999985403 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 59, 503, 319127, 211176919] }, .lucas { root := 5, primeFactors := [2, 159563] }, .lucas { root := 2, primeFactors := [2, 13, 17, 19] }, .lucas { root := 7, primeFactors := [2, 3, 647, 18133] }, .lucas { root := 5, primeFactors := [2, 3, 1511] }, .lucas { root := 11, primeFactors := [2, 5, 151] }])

private theorem cert15659 : Nat.Prime 3999999999999984341 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 19, 59, 178412132024977] }, .lucas { root := 10, primeFactors := [2, 3, 3643, 1020290809] }, .lucas { root := 2, primeFactors := [2, 3, 607] }, .lucas { root := 7, primeFactors := [2, 3, 103, 412739] }, .lucas { root := 2, primeFactors := [2, 206369] }, .lucas { root := 3, primeFactors := [2, 6449] }, .lucas { root := 3, primeFactors := [2, 13, 31] }])

private theorem cert17781 : Nat.Prime 3999999999999982219 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 666666666666663703] }, .lucas { root := 6, primeFactors := [2, 3, 13, 19, 331, 1031, 1318177451] }, .lucas { root := 14, primeFactors := [2, 5, 103] }, .lucas { root := 6, primeFactors := [2, 5, 17, 127, 12211] }, .lucas { root := 2, primeFactors := [2, 3, 5, 11, 37] }])

private theorem cert17849 : Nat.Prime 3999999999999982151 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 5, 389, 5711, 36010423217] }, .lucas { root := 19, primeFactors := [2, 5, 571] }, .lucas { root := 3, primeFactors := [2, 2250651451] }, .lucas { root := 3, primeFactors := [2, 3, 5, 1789, 8387] }, .lucas { root := 6, primeFactors := [2, 3, 149] }, .lucas { root := 2, primeFactors := [2, 7, 599] }])

private theorem cert18047 : Nat.Prime 3999999999999981953 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 6546671, 367186033] }, .lucas { root := 29, primeFactors := [2, 5, 13, 50359] }, .lucas { root := 3, primeFactors := [2, 3, 7, 11, 109] }, .lucas { root := 10, primeFactors := [2, 3, 2549903] }, .lucas { root := 5, primeFactors := [2, 983, 1297] }, .lucas { root := 10, primeFactors := [2, 3] }])

private theorem cert18059 : Nat.Prime 3999999999999981941 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 37, 47, 8017, 14345593819] }, .lucas { root := 5, primeFactors := [2, 3, 167] }, .lucas { root := 7, primeFactors := [2, 3, 2390932303] }, .lucas { root := 5, primeFactors := [2, 3, 11, 41, 857, 1031] }, .lucas { root := 14, primeFactors := [2, 5, 103] }])

private theorem cert18249 : Nat.Prime 3999999999999981751 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 17, 32261, 9724605257] }, .lucas { root := 2, primeFactors := [2, 5, 1613] }, .lucas { root := 3, primeFactors := [2, 13, 31] }, .lucas { root := 3, primeFactors := [2, 1215575657] }, .lucas { root := 3, primeFactors := [2, 857, 177301] }, .lucas { root := 2, primeFactors := [2, 3, 5, 197] }])

def offsets : List ℕ := [113, 117, 209, 239, 309, 419, 449, 491, 503, 509, 651, 699, 701, 777, 989, 1059, 1133, 1167, 1193, 1197, 1223, 1251, 1289, 1311, 1367, 1443, 1451, 1461, 1503, 1541, 1631, 1721, 1793, 1823, 1829, 1851, 1857, 1877, 1893, 1959, 2007, 2157, 2211, 2273, 2297, 2397, 2453, 2459, 2673, 2693, 2813, 2847, 3041, 3159, 3167, 3281, 3351, 3369, 3389, 3489, 3543, 3603, 3663, 3669, 3677, 3881, 3933, 3983, 4049, 4179, 4221, 4443, 4551, 4557, 4563, 4781, 4949, 5063, 5103, 5187, 5259, 5367, 5771, 5859, 6041, 6221, 6399, 6567, 6587, 7199, 7371, 7881, 8087, 8319, 8501, 8651, 8787, 8853, 8949, 9033, 9099, 9197, 9249, 9413, 9707, 10403, 10467, 10997, 11003, 11217, 11619, 12971, 13151, 13263, 13383, 13431, 13547, 13923, 14477, 14597, 15077, 15659, 17781, 17849, 18047, 18059, 18117, 18249]

/-- {s : ℕ // (4000000000000000000 - s).Prime} via F02 delegation or a local Lucas chain. -/
def certSlice0 : List ℕ := [113, 117, 209, 239, 309, 419, 449, 491, 503, 509, 651, 699, 701, 777, 989, 1059]

private theorem certs0 (a : ℕ) (ha : a ∈ certSlice0) :
    Nat.Prime (4000000000000000000 - a) := by
  have checked : certSlice0.all (fun v => decide (v = 113 ∨ v = 117 ∨ v = 209 ∨ v = 239 ∨ v = 309 ∨ v = 419 ∨ v = 449 ∨ v = 491 ∨ v = 503 ∨ v = 509 ∨ v = 651 ∨ v = 699 ∨ v = 701 ∨ v = 777 ∨ v = 989 ∨ v = 1059)) = true := by
    decide +kernel
  rcases of_decide_eq_true ((List.all_eq_true.mp checked) a ha) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert113
  · exact cert117
  · exact cert209
  · exact cert239
  · exact cert309
  · exact cert419
  · exact cert449
  · exact cert491
  · exact cert503
  · exact cert509
  · exact cert651
  · exact cert699
  · exact cert701
  · exact cert777
  · exact cert989
  · exact cert1059

def certSlice1 : List ℕ := [1133, 1167, 1193, 1197, 1223, 1251, 1289, 1311, 1367, 1443, 1451, 1461, 1503, 1541, 1721, 1793]

private theorem certs1 (a : ℕ) (ha : a ∈ certSlice1) :
    Nat.Prime (4000000000000000000 - a) := by
  have checked : certSlice1.all (fun v => decide (v = 1133 ∨ v = 1167 ∨ v = 1193 ∨ v = 1197 ∨ v = 1223 ∨ v = 1251 ∨ v = 1289 ∨ v = 1311 ∨ v = 1367 ∨ v = 1443 ∨ v = 1451 ∨ v = 1461 ∨ v = 1503 ∨ v = 1541 ∨ v = 1721 ∨ v = 1793)) = true := by
    decide +kernel
  rcases of_decide_eq_true ((List.all_eq_true.mp checked) a ha) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert1133
  · exact cert1167
  · exact cert1193
  · exact cert1197
  · exact cert1223
  · exact cert1251
  · exact cert1289
  · exact cert1311
  · exact cert1367
  · exact cert1443
  · exact cert1451
  · exact cert1461
  · exact cert1503
  · exact cert1541
  · exact cert1721
  · exact cert1793

def certSlice2 : List ℕ := [1823, 1829, 1857, 1877, 1893, 2007, 2157, 2273, 2297, 2397, 2453, 2459, 2673, 2693, 3041, 3159]

private theorem certs2 (a : ℕ) (ha : a ∈ certSlice2) :
    Nat.Prime (4000000000000000000 - a) := by
  have checked : certSlice2.all (fun v => decide (v = 1823 ∨ v = 1829 ∨ v = 1857 ∨ v = 1877 ∨ v = 1893 ∨ v = 2007 ∨ v = 2157 ∨ v = 2273 ∨ v = 2297 ∨ v = 2397 ∨ v = 2453 ∨ v = 2459 ∨ v = 2673 ∨ v = 2693 ∨ v = 3041 ∨ v = 3159)) = true := by
    decide +kernel
  rcases of_decide_eq_true ((List.all_eq_true.mp checked) a ha) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert1823
  · exact cert1829
  · exact cert1857
  · exact cert1877
  · exact cert1893
  · exact cert2007
  · exact cert2157
  · exact cert2273
  · exact cert2297
  · exact cert2397
  · exact cert2453
  · exact cert2459
  · exact cert2673
  · exact cert2693
  · exact cert3041
  · exact cert3159

def certSlice3 : List ℕ := [3281, 3351, 3369, 3489, 3543, 3669, 3677, 3881, 3933, 3983, 4049, 4179, 4221, 4443, 4551, 4557]

private theorem certs3 (a : ℕ) (ha : a ∈ certSlice3) :
    Nat.Prime (4000000000000000000 - a) := by
  have checked : certSlice3.all (fun v => decide (v = 3281 ∨ v = 3351 ∨ v = 3369 ∨ v = 3489 ∨ v = 3543 ∨ v = 3669 ∨ v = 3677 ∨ v = 3881 ∨ v = 3933 ∨ v = 3983 ∨ v = 4049 ∨ v = 4179 ∨ v = 4221 ∨ v = 4443 ∨ v = 4551 ∨ v = 4557)) = true := by
    decide +kernel
  rcases of_decide_eq_true ((List.all_eq_true.mp checked) a ha) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert3281
  · exact cert3351
  · exact cert3369
  · exact cert3489
  · exact cert3543
  · exact cert3669
  · exact cert3677
  · exact cert3881
  · exact cert3933
  · exact cert3983
  · exact cert4049
  · exact cert4179
  · exact cert4221
  · exact cert4443
  · exact cert4551
  · exact cert4557

def certSlice4 : List ℕ := [4563, 4781, 4949, 5103, 5259, 5367, 5771, 5859, 6041, 6221, 6567, 6587, 7371, 7881, 8087, 8319]

private theorem certs4 (a : ℕ) (ha : a ∈ certSlice4) :
    Nat.Prime (4000000000000000000 - a) := by
  have checked : certSlice4.all (fun v => decide (v = 4563 ∨ v = 4781 ∨ v = 4949 ∨ v = 5103 ∨ v = 5259 ∨ v = 5367 ∨ v = 5771 ∨ v = 5859 ∨ v = 6041 ∨ v = 6221 ∨ v = 6567 ∨ v = 6587 ∨ v = 7371 ∨ v = 7881 ∨ v = 8087 ∨ v = 8319)) = true := by
    decide +kernel
  rcases of_decide_eq_true ((List.all_eq_true.mp checked) a ha) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert4563
  · exact cert4781
  · exact cert4949
  · exact cert5103
  · exact cert5259
  · exact cert5367
  · exact cert5771
  · exact cert5859
  · exact cert6041
  · exact cert6221
  · exact cert6567
  · exact cert6587
  · exact cert7371
  · exact cert7881
  · exact cert8087
  · exact cert8319

def certSlice5 : List ℕ := [8501, 8651, 8787, 8853, 9033, 9099, 9197, 9249, 9413, 9707, 10467, 10997, 11003, 11619, 12971, 13151]

private theorem certs5 (a : ℕ) (ha : a ∈ certSlice5) :
    Nat.Prime (4000000000000000000 - a) := by
  have checked : certSlice5.all (fun v => decide (v = 8501 ∨ v = 8651 ∨ v = 8787 ∨ v = 8853 ∨ v = 9033 ∨ v = 9099 ∨ v = 9197 ∨ v = 9249 ∨ v = 9413 ∨ v = 9707 ∨ v = 10467 ∨ v = 10997 ∨ v = 11003 ∨ v = 11619 ∨ v = 12971 ∨ v = 13151)) = true := by
    decide +kernel
  rcases of_decide_eq_true ((List.all_eq_true.mp checked) a ha) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert8501
  · exact cert8651
  · exact cert8787
  · exact cert8853
  · exact cert9033
  · exact cert9099
  · exact cert9197
  · exact cert9249
  · exact cert9413
  · exact cert9707
  · exact cert10467
  · exact cert10997
  · exact cert11003
  · exact cert11619
  · exact cert12971
  · exact cert13151

def certSlice6 : List ℕ := [13263, 13383, 13431, 14477, 14597, 15659, 17781, 17849, 18047, 18059, 18249]

private theorem certs6 (a : ℕ) (ha : a ∈ certSlice6) :
    Nat.Prime (4000000000000000000 - a) := by
  have checked : certSlice6.all (fun v => decide (v = 13263 ∨ v = 13383 ∨ v = 13431 ∨ v = 14477 ∨ v = 14597 ∨ v = 15659 ∨ v = 17781 ∨ v = 17849 ∨ v = 18047 ∨ v = 18059 ∨ v = 18249)) = true := by
    decide +kernel
  rcases of_decide_eq_true ((List.all_eq_true.mp checked) a ha) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert13263
  · exact cert13383
  · exact cert13431
  · exact cert14477
  · exact cert14597
  · exact cert15659
  · exact cert17781
  · exact cert17849
  · exact cert18047
  · exact cert18059
  · exact cert18249

set_option maxRecDepth 10000 in
theorem anchors_prime (a : ℕ) (ha : a ∈ offsets) : Nat.Prime (4000000000000000000 - a) := by
  have checked : offsets.all (fun v => decide (v ∈ PostBoundary524288.Anchors.offsets ∨
      v ∈ certSlice0 ∨
      v ∈ certSlice1 ∨
      v ∈ certSlice2 ∨
      v ∈ certSlice3 ∨
      v ∈ certSlice4 ∨
      v ∈ certSlice5 ∨
      v ∈ certSlice6)) = true := by
    decide +kernel
  rcases of_decide_eq_true ((List.all_eq_true.mp checked) a ha) with h02 | h0 | h1 | h2 | h3 | h4 | h5 | h6
  · exact PostBoundary524288.Anchors.anchors_prime a h02
  · exact certs0 a h0
  · exact certs1 a h1
  · exact certs2 a h2
  · exact certs3 a h3
  · exact certs4 a h4
  · exact certs5 a h5
  · exact certs6 a h6

end PostBoundary16252928.Anchors

/-! A contiguous interval of binary Goldbach representations above 4 * 10^18.
The large summands come from Lucas certificates. The small summands come
from the packed sieve proved sound below. -/

namespace PostBoundary16252928.Cover

open PostBoundary524288.Cover

def divisors : List ℕ := (List.range 4047).map (· + 2)
def width : ℕ := 16280000

def survivors : ℕ := lowMask width ^^^ unionBy (period width) divisors

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem periods_checked : divisors.all (fun d => advances width d (period width d)) = true := by
  decide +kernel

theorem survivors_prime {q : ℕ} (hq : 2 ≤ q) (hlt : q < width)
    (hb : survivors.testBit q = true) : Nat.Prime q := by
  by_contra hcomp
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < q) hcomp
  have hlo := (Nat.minFac_prime (by omega : q ≠ 1)).two_le
  have hupper : q.minFac < 4049 := by
    by_contra! hlarge
    have hone := Nat.mul_le_mul hlarge hlarge
    rw [pow_two] at hsq
    change q < 16280000 at hlt
    omega
  have hd : q.minFac ∈ divisors := by
    apply List.mem_map.mpr
    exact ⟨q.minFac - 2, List.mem_range.mpr (by omega), by omega⟩
  have hcheck := (List.all_eq_true.mp periods_checked) q.minFac hd
  obtain ⟨k, hdiv⟩ := Nat.minFac_dvd q
  have hp := multiples_in_mask hcheck k (by simpa only [← hdiv] using hlt)
  rw [← hdiv] at hp
  have hbad := (unionBy_bit (period width) divisors q).2 ⟨q.minFac, hd, hp⟩
  simp [survivors, Nat.testBit_xor, lowMask_bit, hlt, hbad] at hb

end PostBoundary16252928.Cover

namespace PostBoundary16252928.Cover

open PostBoundary524288.Cover
open PostBoundary16252928.Anchors (offsets)

/-- Bit `2*k` selects a certified complement of a large anchor for
the target `4*10^18 + 15990786 + 2*k`. -/
def targetBits : ℕ := unionBy (fun a => survivors >>> (a + 15990786)) offsets

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem targets_checked : advances 262144 2 targetBits = true := by
  decide +kernel

theorem offset_bound {a : ℕ} (h : a ∈ offsets) : a ≤ 27071 := by
  have checked : offsets.all (fun v => decide (v ≤ 27071)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked a h)

end PostBoundary16252928.Cover

open PostBoundary16252928.Anchors (offsets)
open PostBoundary16252928.Cover in
theorem Conjectures.Goldbach.FinitePostBoundaryThrough16252928 :
    ∀ n : ℕ, 4 * 10^18 + 15990786 ≤ n → n < 4 * 10^18 + 16252930 → 2 ∣ n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n := by
  intro n hlo hhi he
  obtain ⟨half, hhalf⟩ := he
  let k := half - 2000000000007995393
  have heq : n = 4000000000000000000 + 15990786 + 2*k := by dsimp [k]; omega
  have hpos : 2*k < 262144 := by omega
  have hbit := PostBoundary524288.Cover.multiples_in_mask targets_checked k hpos
  obtain ⟨a, ha, hsmall⟩ := (PostBoundary524288.Cover.unionBy_bit _ offsets (2*k)).1 hbit
  rw [Nat.testBit_shiftRight] at hsmall
  have bound := offset_bound ha
  have hp := PostBoundary16252928.Anchors.anchors_prime a ha
  have hq := survivors_prime (q := a + 15990786 + 2*k) (by omega)
    (by change _ < 16280000; omega) hsmall
  exact ⟨4000000000000000000 - a, a + 15990786 + 2*k, hp, hq, by omega⟩
