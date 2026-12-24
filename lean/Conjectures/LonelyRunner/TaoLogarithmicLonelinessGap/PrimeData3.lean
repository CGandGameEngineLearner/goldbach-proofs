import Conjectures.LonelyRunner.TaoLogarithmicLonelinessGap.PrimeData3Part0
import Conjectures.LonelyRunner.TaoLogarithmicLonelinessGap.PrimeData3Part50
import Conjectures.LonelyRunner.TaoLogarithmicLonelinessGap.PrimeData3Part100
import Conjectures.LonelyRunner.TaoLogarithmicLonelinessGap.PrimeBand

namespace LonelyRunner


open Band3Values
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def primeBand3 : List PrimeBlock := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22, row23, row24, row25, row26, row27, row28, row29, row30, row31, row32, row33, row34, row35, row36, row37, row38, row39, row40, row41, row42, row43, row44, row45, row46, row47, row48, row49, row50, row51, row52, row53, row54, row55, row56, row57, row58, row59, row60, row61, row62, row63, row64, row65, row66, row67, row68, row69, row70, row71, row72, row73, row74, row75, row76, row77, row78, row79, row80, row81, row82, row83, row84, row85, row86, row87, row88, row89, row90, row91, row92, row93, row94, row95, row96, row97, row98, row99, row100, row101, row102, row103, row104, row105, row106, row107, row108, row109, row110, row111]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem primeBand3_verified : ∀ b ∈ primeBand3, b.Numeric ∧ b.Counted := by
  exact primeBlock_cons checked0 ( primeBlock_cons checked1 ( primeBlock_cons checked2 ( primeBlock_cons checked3 ( primeBlock_cons checked4 ( primeBlock_cons checked5 ( primeBlock_cons checked6 ( primeBlock_cons checked7 ( primeBlock_cons checked8 ( primeBlock_cons checked9 ( primeBlock_cons checked10 ( primeBlock_cons checked11 ( primeBlock_cons checked12 ( primeBlock_cons checked13 ( primeBlock_cons checked14 ( primeBlock_cons checked15 ( primeBlock_cons checked16 ( primeBlock_cons checked17 ( primeBlock_cons checked18 ( primeBlock_cons checked19 ( primeBlock_cons checked20 ( primeBlock_cons checked21 ( primeBlock_cons checked22 ( primeBlock_cons checked23 ( primeBlock_cons checked24 ( primeBlock_cons checked25 ( primeBlock_cons checked26 ( primeBlock_cons checked27 ( primeBlock_cons checked28 ( primeBlock_cons checked29 ( primeBlock_cons checked30 ( primeBlock_cons checked31 ( primeBlock_cons checked32 ( primeBlock_cons checked33 ( primeBlock_cons checked34 ( primeBlock_cons checked35 ( primeBlock_cons checked36 ( primeBlock_cons checked37 ( primeBlock_cons checked38 ( primeBlock_cons checked39 ( primeBlock_cons checked40 ( primeBlock_cons checked41 ( primeBlock_cons checked42 ( primeBlock_cons checked43 ( primeBlock_cons checked44 ( primeBlock_cons checked45 ( primeBlock_cons checked46 ( primeBlock_cons checked47 ( primeBlock_cons checked48 ( primeBlock_cons checked49 ( primeBlock_cons checked50 ( primeBlock_cons checked51 ( primeBlock_cons checked52 ( primeBlock_cons checked53 ( primeBlock_cons checked54 ( primeBlock_cons checked55 ( primeBlock_cons checked56 ( primeBlock_cons checked57 ( primeBlock_cons checked58 ( primeBlock_cons checked59 ( primeBlock_cons checked60 ( primeBlock_cons checked61 ( primeBlock_cons checked62 ( primeBlock_cons checked63 ( primeBlock_cons checked64 ( primeBlock_cons checked65 ( primeBlock_cons checked66 ( primeBlock_cons checked67 ( primeBlock_cons checked68 ( primeBlock_cons checked69 ( primeBlock_cons checked70 ( primeBlock_cons checked71 ( primeBlock_cons checked72 ( primeBlock_cons checked73 ( primeBlock_cons checked74 ( primeBlock_cons checked75 ( primeBlock_cons checked76 ( primeBlock_cons checked77 ( primeBlock_cons checked78 ( primeBlock_cons checked79 ( primeBlock_cons checked80 ( primeBlock_cons checked81 ( primeBlock_cons checked82 ( primeBlock_cons checked83 ( primeBlock_cons checked84 ( primeBlock_cons checked85 ( primeBlock_cons checked86 ( primeBlock_cons checked87 ( primeBlock_cons checked88 ( primeBlock_cons checked89 ( primeBlock_cons checked90 ( primeBlock_cons checked91 ( primeBlock_cons checked92 ( primeBlock_cons checked93 ( primeBlock_cons checked94 ( primeBlock_cons checked95 ( primeBlock_cons checked96 ( primeBlock_cons checked97 ( primeBlock_cons checked98 ( primeBlock_cons checked99 ( primeBlock_cons checked100 ( primeBlock_cons checked101 ( primeBlock_cons checked102 ( primeBlock_cons checked103 ( primeBlock_cons checked104 ( primeBlock_cons checked105 ( primeBlock_cons checked106 ( primeBlock_cons checked107 ( primeBlock_cons checked108 ( primeBlock_cons checked109 ( primeBlock_cons checked110 ( primeBlock_cons checked111 (by simp))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem primeBand3_chain : primeChain 81281 20321 primeBand3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem primeBand3_numerators : 10^6 * relNumerator primeBand3 ≤ 107766*2^64 ∧
    10^6 * absNumerator primeBand3 ≤ 1116*2^64 := by constructor <;> decide +kernel

end LonelyRunner
