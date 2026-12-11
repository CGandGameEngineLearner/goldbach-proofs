import Conjectures.Goldbach.FinitePostBoundaryThrough524288

/-!
Finite interval F04 in the finite Goldbach coverage series. The generic
bitmap lemmas are reused from the verified module
`Conjectures.Goldbach.FinitePostBoundaryThrough524288` (Anders Hafreager
chain, Apache License 2.0). This block extends the separate-block record
from F03 (right end `4 * 10^18 + 786432`) through `4 * 10^18 + 1048576`,
the next power of two. Because a complement `q = a + 786434 + 2 * k` of an
anchor now exceeds the F03 sieve width, a fresh packed sieve is used: the
small-factor bitmap runs through 1032 over a window of width 1067008, so
every survivor below the bound is prime (any composite below 1067008 has a
prime factor below 1033, hence at most 1032). The 58 anchors are odd
offsets `a` with `4 * 10^18 - a` prime, certified here with fresh Lucas
witnesses; the full `p - 1` factorisations and primitive roots were computed
with SymPy and re-validated independently. A greedy set-cover over the
131072 targets selected the anchor list; the kernel re-checks the
whole cover, so the selection only needs to be complete, not optimal.
-/
namespace PostBoundary1048576.Anchors

private theorem cert1289 : Nat.Prime 3999999999999998711 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 5, 271, 439, 1128641, 2978999] }, .lucas { root := 3, primeFactors := [2, 5, 3527] }, .lucas { root := 5, primeFactors := [2, 41, 43] }, .lucas { root := 7, primeFactors := [2, 11, 135409] }, .lucas { root := 11, primeFactors := [2, 3, 7, 13, 31] }])

private theorem cert1503 : Nat.Prime 3999999999999998497 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 41666666666666651] }, .lucas { root := 2, primeFactors := [2, 5, 7, 19, 23, 739, 1187, 310559] }, .lucas { root := 2, primeFactors := [2, 593] }, .lucas { root := 7, primeFactors := [2, 31, 5009] }, .lucas { root := 3, primeFactors := [2, 313] }])

private theorem cert7371 : Nat.Prime 3999999999999992629 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 34843, 9566723110333] }, .lucas { root := 2, primeFactors := [2, 3, 5807] }, .lucas { root := 5, primeFactors := [2, 2903] }, .lucas { root := 5, primeFactors := [2, 1451] }, .lucas { root := 2, primeFactors := [2, 5, 29] }, .lucas { root := 5, primeFactors := [2, 3, 7109, 112143329] }, .lucas { root := 2, primeFactors := [2, 1777] }, .lucas { root := 5, primeFactors := [2, 3, 37] }, .lucas { root := 3, primeFactors := [2, 11, 318589] }, .lucas { root := 2, primeFactors := [2, 3, 139, 191] }])

private theorem cert14597 : Nat.Prime 3999999999999985403 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 59, 503, 319127, 211176919] }, .lucas { root := 5, primeFactors := [2, 159563] }, .lucas { root := 2, primeFactors := [2, 13, 17, 19] }, .lucas { root := 7, primeFactors := [2, 3, 647, 18133] }, .lucas { root := 5, primeFactors := [2, 3, 1511] }, .lucas { root := 11, primeFactors := [2, 5, 151] }])

private theorem cert2397 : Nat.Prime 3999999999999997603 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 19, 29, 113, 509869934729] }, .lucas { root := 15, primeFactors := [2, 7, 11, 431, 274349] }, .lucas { root := 2, primeFactors := [2, 107, 641] }])

private theorem cert8651 : Nat.Prime 3999999999999991349 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 999999999999997837] }, .lucas { root := 2, primeFactors := [2, 3, 7, 659, 18064889081581] }, .lucas { root := 2, primeFactors := [2, 3, 5, 11, 46817, 53149] }, .lucas { root := 3, primeFactors := [2, 7, 11, 19] }, .lucas { root := 6, primeFactors := [2, 3, 43, 103] }])

private theorem cert9413 : Nat.Prime 3999999999999990587 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 313, 7193, 117331, 7571167] }, .lucas { root := 3, primeFactors := [2, 29, 31] }, .lucas { root := 3, primeFactors := [2, 3, 5, 3911] }, .lucas { root := 13, primeFactors := [2, 5, 17, 23] }, .lucas { root := 3, primeFactors := [2, 3, 1261861] }, .lucas { root := 2, primeFactors := [2, 3, 5, 21031] }, .lucas { root := 12, primeFactors := [2, 3, 5, 701] }])

private theorem cert9249 : Nat.Prime 3999999999999990751 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 5333333333333321] }, .lucas { root := 3, primeFactors := [2, 5, 7, 952381, 19999999] }, .lucas { root := 6, primeFactors := [2, 3, 5, 11, 13, 37] }, .lucas { root := 3, primeFactors := [2, 3, 239, 4649] }, .lucas { root := 3, primeFactors := [2, 7, 83] }])

private theorem cert3933 : Nat.Prime 3999999999999996067 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 83, 6607, 1215699790231] }, .lucas { root := 3, primeFactors := [2, 3, 367] }, .lucas { root := 6, primeFactors := [2, 3, 5, 13507775447] }, .lucas { root := 5, primeFactors := [2, 11, 5351, 114743] }, .lucas { root := 11, primeFactors := [2, 5, 107] }, .lucas { root := 5, primeFactors := [2, 103, 557] }])

private theorem cert5771 : Nat.Prime 3999999999999994229 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 7, 17, 107, 19447, 576924001] }, .lucas { root := 3, primeFactors := [2, 3, 7, 463] }, .lucas { root := 14, primeFactors := [2, 3, 5, 131, 367] }])

private theorem cert6567 : Nat.Prime 3999999999999993433 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 23, 71, 73847, 1382068943] }, .lucas { root := 5, primeFactors := [2, 36923] }, .lucas { root := 2, primeFactors := [2, 18461] }, .lucas { root := 2, primeFactors := [2, 5, 13, 71] }, .lucas { root := 5, primeFactors := [2, 23, 30044977] }, .lucas { root := 5, primeFactors := [2, 3, 13, 89, 541] }])

private theorem cert15659 : Nat.Prime 3999999999999984341 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 19, 59, 178412132024977] }, .lucas { root := 10, primeFactors := [2, 3, 3643, 1020290809] }, .lucas { root := 2, primeFactors := [2, 3, 607] }, .lucas { root := 7, primeFactors := [2, 3, 103, 412739] }, .lucas { root := 2, primeFactors := [2, 206369] }, .lucas { root := 3, primeFactors := [2, 6449] }, .lucas { root := 3, primeFactors := [2, 13, 31] }])

private theorem cert11003 : Nat.Prime 3999999999999988997 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 79, 919, 50377, 24856067] }, .lucas { root := 5, primeFactors := [2, 3, 2099] }, .lucas { root := 2, primeFactors := [2, 1049] }, .lucas { root := 3, primeFactors := [2, 131] }, .lucas { root := 5, primeFactors := [2, 19, 654107] }, .lucas { root := 2, primeFactors := [2, 251, 1303] }, .lucas { root := 6, primeFactors := [2, 3, 7, 31] }])

private theorem cert17781 : Nat.Prime 3999999999999982219 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 666666666666663703] }, .lucas { root := 6, primeFactors := [2, 3, 13, 19, 331, 1031, 1318177451] }, .lucas { root := 14, primeFactors := [2, 5, 103] }, .lucas { root := 6, primeFactors := [2, 5, 17, 127, 12211] }, .lucas { root := 2, primeFactors := [2, 3, 5, 11, 37] }])

private theorem cert14477 : Nat.Prime 3999999999999985523 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 31, 53, 179, 331, 20545248923] }, .lucas { root := 5, primeFactors := [2, 11, 59, 233, 67933] }, .lucas { root := 2, primeFactors := [2, 3, 17, 37] }])

private theorem cert9099 : Nat.Prime 3999999999999990901 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 397, 577, 8849, 6577763] }, .lucas { root := 3, primeFactors := [2, 7, 79] }, .lucas { root := 2, primeFactors := [2, 19, 173099] }, .lucas { root := 2, primeFactors := [2, 23, 53, 71] }])

private theorem cert9707 : Nat.Prime 3999999999999990293 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 53, 283, 616073, 108219499] }, .lucas { root := 3, primeFactors := [2, 53, 1453] }, .lucas { root := 2, primeFactors := [2, 3, 11] }, .lucas { root := 2, primeFactors := [2, 3, 18036583] }, .lucas { root := 5, primeFactors := [2, 3, 367, 8191] }, .lucas { root := 17, primeFactors := [2, 3, 5, 7, 13] }])

private theorem cert13263 : Nat.Prime 3999999999999986737 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 13, 6410256410256389] }, .lucas { root := 2, primeFactors := [2, 643, 2492323643179] }, .lucas { root := 3, primeFactors := [2, 3, 138462424621] }, .lucas { root := 7, primeFactors := [2, 3, 5, 13, 89, 739, 2699] }, .lucas { root := 2, primeFactors := [2, 19, 71] }])

private theorem cert989 : Nat.Prime 3999999999999999011 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 89, 103, 347, 125748636649] }, .lucas { root := 17, primeFactors := [2, 3, 5239526527] }, .lucas { root := 3, primeFactors := [2, 3, 13, 19, 392827] }, .lucas { root := 2, primeFactors := [2, 3, 7, 47, 199] }])

private theorem cert8787 : Nat.Prime 3999999999999991213 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 43, 257, 313, 1297, 1693, 14629] }, .lucas { root := 10, primeFactors := [2, 3] }, .lucas { root := 2, primeFactors := [2, 3, 47] }, .lucas { root := 2, primeFactors := [2, 3, 23, 53] }])

private theorem cert3881 : Nat.Prime 3999999999999996119 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 887, 1410859, 228309889] }, .lucas { root := 2, primeFactors := [2, 3, 2903] }, .lucas { root := 5, primeFactors := [2, 1451] }, .lucas { root := 2, primeFactors := [2, 5, 29] }, .lucas { root := 7, primeFactors := [2, 3, 457, 1301] }, .lucas { root := 2, primeFactors := [2, 5, 13] }])

private theorem cert8949 : Nat.Prime 3999999999999991051 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 7, 79, 751, 13789, 1552207] }, .lucas { root := 7, primeFactors := [2, 3, 383] }, .lucas { root := 3, primeFactors := [2, 3, 61, 4241] }, .lucas { root := 3, primeFactors := [2, 5, 53] }])

private theorem cert1793 : Nat.Prime 3999999999999998207 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 17, 36085319, 3260247161] }, .lucas { root := 7, primeFactors := [2, 827, 21817] }, .lucas { root := 7, primeFactors := [2, 3, 101] }, .lucas { root := 3, primeFactors := [2, 5, 73, 1116523] }, .lucas { root := 2, primeFactors := [2, 3, 11, 5639] }, .lucas { root := 7, primeFactors := [2, 2819] }, .lucas { root := 2, primeFactors := [2, 1409] }, .lucas { root := 3, primeFactors := [2, 11] }])

private theorem cert4221 : Nat.Prime 3999999999999995779 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 19, 23, 37, 41231162512627] }, .lucas { root := 2, primeFactors := [2, 3, 97, 25561, 2771563] }, .lucas { root := 11, primeFactors := [2, 3, 5, 71] }, .lucas { root := 3, primeFactors := [2, 3, 607, 761] }])

private theorem cert6587 : Nat.Prime 3999999999999993413 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 37861, 1553670780269] }, .lucas { root := 2, primeFactors := [2, 3, 5, 631] }, .lucas { root := 2, primeFactors := [2, 29, 947, 3037, 4657] }, .lucas { root := 2, primeFactors := [2, 3, 11, 23] }, .lucas { root := 15, primeFactors := [2, 3, 97] }])

private theorem cert11619 : Nat.Prime 3999999999999988381 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 11, 17, 29, 2083, 5901737197] }, .lucas { root := 2, primeFactors := [2, 3, 347] }, .lucas { root := 7, primeFactors := [2, 3, 53, 59, 157279] }, .lucas { root := 3, primeFactors := [2, 3, 11, 2383] }, .lucas { root := 5, primeFactors := [2, 3, 397] }])

private theorem cert9033 : Nat.Prime 3999999999999990967 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 67, 173, 8216555537753] }, .lucas { root := 3, primeFactors := [2, 1759, 20983, 27827] }, .lucas { root := 6, primeFactors := [2, 3, 293] }, .lucas { root := 3, primeFactors := [2, 3, 13, 269] }, .lucas { root := 2, primeFactors := [2, 13913] }, .lucas { root := 3, primeFactors := [2, 37, 47] }])

private theorem cert18059 : Nat.Prime 3999999999999981941 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 37, 47, 8017, 14345593819] }, .lucas { root := 5, primeFactors := [2, 3, 167] }, .lucas { root := 7, primeFactors := [2, 3, 2390932303] }, .lucas { root := 5, primeFactors := [2, 3, 11, 41, 857, 1031] }, .lucas { root := 14, primeFactors := [2, 5, 103] }])

private theorem cert13151 : Nat.Prime 3999999999999986849 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 19, 1063, 6189037975937] }, .lucas { root := 3, primeFactors := [2, 3, 59] }, .lucas { root := 3, primeFactors := [2, 17, 443, 6420377] }, .lucas { root := 3, primeFactors := [2, 173, 4639] }, .lucas { root := 3, primeFactors := [2, 3, 773] }])

private theorem cert10467 : Nat.Prime 3999999999999989533 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 59, 739, 7645084592861] }, .lucas { root := 10, primeFactors := [2, 5, 11, 13, 101, 401, 5077] }, .lucas { root := 2, primeFactors := [2, 3, 47] }])

private theorem cert1823 : Nat.Prime 3999999999999998177 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 13, 564437, 2433622129] }, .lucas { root := 2, primeFactors := [2, 73, 1933] }, .lucas { root := 5, primeFactors := [2, 3, 7, 23] }, .lucas { root := 41, primeFactors := [2, 3, 7, 71, 102013] }, .lucas { root := 5, primeFactors := [2, 3, 8501] }, .lucas { root := 7, primeFactors := [2, 5, 17] }])

private theorem cert3351 : Nat.Prime 3999999999999996649 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 114553, 362743, 445657] }, .lucas { root := 7, primeFactors := [2, 3, 37, 43] }, .lucas { root := 6, primeFactors := [2, 3, 60457] }, .lucas { root := 13, primeFactors := [2, 3, 11, 229] }, .lucas { root := 10, primeFactors := [2, 3, 31, 599] }])

private theorem cert2157 : Nat.Prime 3999999999999997843 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 3118387, 213785738161] }, .lucas { root := 2, primeFactors := [2, 3, 23, 59, 383] }, .lucas { root := 13, primeFactors := [2, 3, 5, 890773909] }, .lucas { root := 6, primeFactors := [2, 3, 74231159] }, .lucas { root := 7, primeFactors := [2, 43, 863153] }, .lucas { root := 3, primeFactors := [2, 73, 739] }])

private theorem cert3677 : Nat.Prime 3999999999999996323 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 47, 1674949, 2309605817] }, .lucas { root := 2, primeFactors := [2, 3, 11, 12689] }, .lucas { root := 3, primeFactors := [2, 13, 61] }, .lucas { root := 3, primeFactors := [2, 7, 5399, 7639] }, .lucas { root := 7, primeFactors := [2, 2699] }, .lucas { root := 2, primeFactors := [2, 19, 71] }, .lucas { root := 7, primeFactors := [2, 3, 19, 67] }])

private theorem cert5103 : Nat.Prime 3999999999999994897 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 367, 227066303360581] }, .lucas { root := 2, primeFactors := [2, 3, 5, 43, 88010195101] }, .lucas { root := 2, primeFactors := [2, 3, 5, 17, 17256901] }, .lucas { root := 10, primeFactors := [2, 3, 5, 23, 41, 61] }])

private theorem cert1541 : Nat.Prime 3999999999999998459 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 821, 6043831, 403064479] }, .lucas { root := 3, primeFactors := [2, 3, 5, 13, 15497] }, .lucas { root := 3, primeFactors := [2, 13, 149] }, .lucas { root := 3, primeFactors := [2, 3, 79, 94483] }, .lucas { root := 2, primeFactors := [2, 3, 29, 181] }])

private theorem cert2273 : Nat.Prime 3999999999999997727 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 83, 9370843, 2571421327] }, .lucas { root := 2, primeFactors := [2, 3, 13, 17, 37, 191] }, .lucas { root := 5, primeFactors := [2, 3, 17, 139, 293, 619] }])

private theorem cert7881 : Nat.Prime 3999999999999992119 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 13, 5639, 481469, 18888391] }, .lucas { root := 7, primeFactors := [2, 2819] }, .lucas { root := 2, primeFactors := [2, 1409] }, .lucas { root := 3, primeFactors := [2, 11] }, .lucas { root := 2, primeFactors := [2, 13, 47, 197] }, .lucas { root := 3, primeFactors := [2, 3, 5, 2591] }, .lucas { root := 7, primeFactors := [2, 5, 7, 37] }])

private theorem cert4949 : Nat.Prime 3999999999999995051 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 29, 26863409, 102690641] }, .lucas { root := 3, primeFactors := [2, 11, 13, 59, 199] }, .lucas { root := 3, primeFactors := [2, 5, 13, 293, 337] }])

private theorem cert3489 : Nat.Prime 3999999999999996511 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 7, 47, 146407, 2768095039] }, .lucas { root := 5, primeFactors := [2, 3, 13, 1877] }, .lucas { root := 2, primeFactors := [2, 7, 67] }, .lucas { root := 3, primeFactors := [2, 3, 647, 713059] }, .lucas { root := 2, primeFactors := [2, 3, 118843] }, .lucas { root := 2, primeFactors := [2, 3, 29, 683] }])

private theorem cert18047 : Nat.Prime 3999999999999981953 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 6546671, 367186033] }, .lucas { root := 29, primeFactors := [2, 5, 13, 50359] }, .lucas { root := 3, primeFactors := [2, 3, 7, 11, 109] }, .lucas { root := 10, primeFactors := [2, 3, 2549903] }, .lucas { root := 5, primeFactors := [2, 983, 1297] }, .lucas { root := 10, primeFactors := [2, 3] }])

private theorem cert3669 : Nat.Prime 3999999999999996331 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 13, 23, 3581, 124526914469] }, .lucas { root := 2, primeFactors := [2, 5, 179] }, .lucas { root := 2, primeFactors := [2, 11, 2830157147] }, .lucas { root := 2, primeFactors := [2, 79, 2417, 7411] }, .lucas { root := 3, primeFactors := [2, 151] }, .lucas { root := 2, primeFactors := [2, 3, 5, 13, 19] }])

private theorem cert17849 : Nat.Prime 3999999999999982151 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 5, 389, 5711, 36010423217] }, .lucas { root := 19, primeFactors := [2, 5, 571] }, .lucas { root := 3, primeFactors := [2, 2250651451] }, .lucas { root := 3, primeFactors := [2, 3, 5, 1789, 8387] }, .lucas { root := 6, primeFactors := [2, 3, 149] }, .lucas { root := 2, primeFactors := [2, 7, 599] }])

private theorem cert4443 : Nat.Prime 3999999999999995557 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 37, 751, 11996017322249] }, .lucas { root := 3, primeFactors := [2, 163, 9199399787] }, .lucas { root := 2, primeFactors := [2, 83, 55418071] }, .lucas { root := 3, primeFactors := [2, 3, 5, 197, 9377] }, .lucas { root := 3, primeFactors := [2, 293] }])

private theorem cert1631 : Nat.Prime 3999999999999998369 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 37, 277, 17921, 5624461] }, .lucas { root := 3, primeFactors := [2, 5, 7] }, .lucas { root := 7, primeFactors := [2, 3, 5, 31247] }, .lucas { root := 5, primeFactors := [2, 17, 919] }])

private theorem cert2211 : Nat.Prime 3999999999999997789 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 333333333333333149] }, .lucas { root := 2, primeFactors := [2, 29, 37, 77663870767319] }, .lucas { root := 7, primeFactors := [2, 11, 101, 337, 103715837] }, .lucas { root := 2, primeFactors := [2, 7, 3704137] }, .lucas { root := 5, primeFactors := [2, 3, 154339] }, .lucas { root := 3, primeFactors := [2, 3, 29, 887] }])

private theorem cert5859 : Nat.Prime 3999999999999994141 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 31, 2150537634408599] }, .lucas { root := 7, primeFactors := [2, 47, 463, 49412656459] }, .lucas { root := 3, primeFactors := [2, 3, 11, 1061, 235211] }, .lucas { root := 2, primeFactors := [2, 5, 53] }, .lucas { root := 2, primeFactors := [2, 5, 43, 547] }])

private theorem cert2453 : Nat.Prime 3999999999999997547 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 5087, 3640471, 15428107] }, .lucas { root := 5, primeFactors := [2, 2543] }, .lucas { root := 5, primeFactors := [2, 31, 41] }, .lucas { root := 3, primeFactors := [2, 3, 5, 121349] }, .lucas { root := 2, primeFactors := [2, 23, 1319] }, .lucas { root := 13, primeFactors := [2, 659] }, .lucas { root := 3, primeFactors := [2, 3, 263, 3259] }, .lucas { root := 3, primeFactors := [2, 3, 181] }])

private theorem cert8501 : Nat.Prime 3999999999999991499 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 14911891, 19160164577] }, .lucas { root := 2, primeFactors := [2, 3, 5, 7, 17, 4177] }, .lucas { root := 5, primeFactors := [2, 3, 29] }, .lucas { root := 3, primeFactors := [2, 7, 907, 94307] }, .lucas { root := 2, primeFactors := [2, 61, 773] }])

private theorem cert4563 : Nat.Prime 3999999999999995437 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 19, 17543859649122787] }, .lucas { root := 2, primeFactors := [2, 3, 7, 59672992003819] }, .lucas { root := 3, primeFactors := [2, 3, 29, 53, 19891, 325309] }, .lucas { root := 2, primeFactors := [2, 3, 5, 13, 17] }, .lucas { root := 2, primeFactors := [2, 3, 27109] }, .lucas { root := 7, primeFactors := [2, 3, 251] }])

private theorem cert8087 : Nat.Prime 3999999999999991913 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 467, 1459, 733834003813] }, .lucas { root := 3, primeFactors := [2, 3] }, .lucas { root := 2, primeFactors := [2, 3, 7, 13, 672009161] }, .lucas { root := 6, primeFactors := [2, 5, 43, 390703] }, .lucas { root := 3, primeFactors := [2, 3, 13, 5009] }, .lucas { root := 3, primeFactors := [2, 313] }])

private theorem cert18249 : Nat.Prime 3999999999999981751 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 17, 32261, 9724605257] }, .lucas { root := 2, primeFactors := [2, 5, 1613] }, .lucas { root := 3, primeFactors := [2, 13, 31] }, .lucas { root := 3, primeFactors := [2, 1215575657] }, .lucas { root := 3, primeFactors := [2, 857, 177301] }, .lucas { root := 2, primeFactors := [2, 3, 5, 197] }])

private theorem cert13383 : Nat.Prime 3999999999999986617 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 71, 24439, 96052123261] }, .lucas { root := 6, primeFactors := [2, 3, 4073] }, .lucas { root := 3, primeFactors := [2, 509] }, .lucas { root := 2, primeFactors := [2, 3, 5, 67, 89, 109, 821] }])

private theorem cert2693 : Nat.Prime 3999999999999997307 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17625371, 113472788743] }, .lucas { root := 7, primeFactors := [2, 5, 7, 251791] }, .lucas { root := 3, primeFactors := [2, 3, 5, 7, 11, 109] }, .lucas { root := 3, primeFactors := [2, 3, 17, 53, 379, 18461] }, .lucas { root := 2, primeFactors := [2, 5, 13, 71] }])

private theorem cert8319 : Nat.Prime 3999999999999991681 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 5, 7, 11, 593, 724223803] }, .lucas { root := 7, primeFactors := [2, 3, 43, 73, 38453] }, .lucas { root := 2, primeFactors := [2, 9613] }, .lucas { root := 2, primeFactors := [2, 3, 89] }])

private theorem cert10997 : Nat.Prime 3999999999999989003 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 153098117, 13063517953] }, .lucas { root := 2, primeFactors := [2, 4409, 8681] }, .lucas { root := 3, primeFactors := [2, 19, 29] }, .lucas { root := 15, primeFactors := [2, 5, 7, 31] }, .lucas { root := 5, primeFactors := [2, 3, 61, 278849] }, .lucas { root := 3, primeFactors := [2, 4357] }, .lucas { root := 2, primeFactors := [2, 3, 11] }])

private theorem cert1193 : Nat.Prime 3999999999999998807 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 4330853, 65971827193] }, .lucas { root := 2, primeFactors := [2, 17, 63689] }, .lucas { root := 3, primeFactors := [2, 19, 419] }, .lucas { root := 5, primeFactors := [2, 3, 2748826133] }, .lucas { root := 3, primeFactors := [2, 13, 29, 53, 163, 211] }])

private theorem cert5259 : Nat.Prime 3999999999999994741 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 5, 2441, 2497513, 3645121] }, .lucas { root := 6, primeFactors := [2, 5, 61] }, .lucas { root := 5, primeFactors := [2, 3, 19, 5477] }, .lucas { root := 2, primeFactors := [2, 37] }, .lucas { root := 11, primeFactors := [2, 3, 5, 3797] }, .lucas { root := 2, primeFactors := [2, 13, 73] }])

def offsets : List ℕ := [1289, 1503, 7371, 14597, 2397, 8651, 9413, 9249, 3933, 5771, 6567, 15659, 11003, 17781, 14477, 9099, 9707, 13263, 989, 8787, 3881, 8949, 1793, 4221, 6587, 11619, 9033, 18059, 13151, 10467, 1823, 3351, 2157, 3677, 5103, 1541, 2273, 7881, 4949, 3489, 18047, 3669, 17849, 4443, 1631, 2211, 5859, 2453, 8501, 4563, 8087, 18249, 13383, 2693, 8319, 10997, 1193, 5259]

private def certifiedOffsets : List {s : ℕ // (4000000000000000000 - s).Prime} :=
  [⟨1289, cert1289⟩, ⟨1503, cert1503⟩, ⟨7371, cert7371⟩, ⟨14597, cert14597⟩,
   ⟨2397, cert2397⟩, ⟨8651, cert8651⟩, ⟨9413, cert9413⟩, ⟨9249, cert9249⟩,
   ⟨3933, cert3933⟩, ⟨5771, cert5771⟩, ⟨6567, cert6567⟩, ⟨15659, cert15659⟩,
   ⟨11003, cert11003⟩, ⟨17781, cert17781⟩, ⟨14477, cert14477⟩, ⟨9099, cert9099⟩,
   ⟨9707, cert9707⟩, ⟨13263, cert13263⟩, ⟨989, cert989⟩, ⟨8787, cert8787⟩,
   ⟨3881, cert3881⟩, ⟨8949, cert8949⟩, ⟨1793, cert1793⟩, ⟨4221, cert4221⟩,
   ⟨6587, cert6587⟩, ⟨11619, cert11619⟩, ⟨9033, cert9033⟩, ⟨18059, cert18059⟩,
   ⟨13151, cert13151⟩, ⟨10467, cert10467⟩, ⟨1823, cert1823⟩, ⟨3351, cert3351⟩,
   ⟨2157, cert2157⟩, ⟨3677, cert3677⟩, ⟨5103, cert5103⟩, ⟨1541, cert1541⟩,
   ⟨2273, cert2273⟩, ⟨7881, cert7881⟩, ⟨4949, cert4949⟩, ⟨3489, cert3489⟩,
   ⟨18047, cert18047⟩, ⟨3669, cert3669⟩, ⟨17849, cert17849⟩, ⟨4443, cert4443⟩,
   ⟨1631, cert1631⟩, ⟨2211, cert2211⟩, ⟨5859, cert5859⟩, ⟨2453, cert2453⟩,
   ⟨8501, cert8501⟩, ⟨4563, cert4563⟩, ⟨8087, cert8087⟩, ⟨18249, cert18249⟩,
   ⟨13383, cert13383⟩, ⟨2693, cert2693⟩, ⟨8319, cert8319⟩, ⟨10997, cert10997⟩,
   ⟨1193, cert1193⟩, ⟨5259, cert5259⟩]

/-- Lucas certificates establish primality of every large summand. -/
theorem anchors_prime (a : ℕ) (ha : a ∈ offsets) : Nat.Prime (4000000000000000000 - a) := by
  have hm : a ∈ certifiedOffsets.map Subtype.val := ha
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp hm
  exact s.property

end PostBoundary1048576.Anchors

/-! A contiguous interval of binary Goldbach representations above 4 * 10^18.
The large summands come from Lucas certificates. The small summands come
from the packed sieve proved sound below. -/

namespace PostBoundary1048576.Cover

open PostBoundary524288.Cover

def divisors : List ℕ := (List.range 1031).map (· + 2)
def width : ℕ := 1067008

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
  have hupper : q.minFac < 1033 := by
    by_contra! hlarge
    have hone := Nat.mul_le_mul hlarge hlarge
    rw [pow_two] at hsq
    change q < 1067008 at hlt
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

end PostBoundary1048576.Cover

namespace PostBoundary1048576.Cover

open PostBoundary524288.Cover
open PostBoundary1048576.Anchors (offsets)

/-- Bit `2*k` selects a certified complement of a large anchor for
the target `4*10^18 + 786434 + 2*k`. -/
def targetBits : ℕ := unionBy (fun a => survivors >>> (a + 786434)) offsets

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem targets_checked : advances 262144 2 targetBits = true := by
  decide +kernel

theorem offset_bound {a : ℕ} (h : a ∈ offsets) : a ≤ 18249 := by
  have checked : offsets.all (fun v => decide (v ≤ 18249)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked a h)

end PostBoundary1048576.Cover

open PostBoundary1048576.Anchors (offsets)
open PostBoundary1048576.Cover in
theorem Conjectures.Goldbach.FinitePostBoundaryThrough1048576 :
    ∀ n : ℕ, 4 * 10^18 + 786434 ≤ n → n < 4 * 10^18 + 1048578 → 2 ∣ n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n := by
  intro n hlo hhi he
  obtain ⟨half, hhalf⟩ := he
  let k := half - 2000000000000393217
  have heq : n = 4000000000000000000 + 786434 + 2*k := by dsimp [k]; omega
  have hpos : 2*k < 262144 := by omega
  have hbit := PostBoundary524288.Cover.multiples_in_mask targets_checked k hpos
  obtain ⟨a, ha, hsmall⟩ := (PostBoundary524288.Cover.unionBy_bit _ offsets (2*k)).1 hbit
  rw [Nat.testBit_shiftRight] at hsmall
  have bound := offset_bound ha
  have hp := PostBoundary1048576.Anchors.anchors_prime a ha
  have hq := survivors_prime (q := a + 786434 + 2*k) (by omega)
    (by change _ < 1067008; omega) hsmall
  exact ⟨4000000000000000000 - a, a + 786434 + 2*k, hp, hq, by omega⟩
