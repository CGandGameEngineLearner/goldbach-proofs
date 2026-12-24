import Conjectures.LonelyRunner.TaoLogarithmicLonelinessGap.PrimeData5Part0
import Conjectures.LonelyRunner.TaoLogarithmicLonelinessGap.PrimeData5Part22
import Conjectures.LonelyRunner.TaoLogarithmicLonelinessGap.PrimeData5Part44
import Conjectures.LonelyRunner.TaoLogarithmicLonelinessGap.PrimeData5Part66
import Conjectures.LonelyRunner.TaoLogarithmicLonelinessGap.PrimeData5Part88
import Conjectures.LonelyRunner.TaoLogarithmicLonelinessGap.PrimeBand

namespace LonelyRunner


open Band5Values
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def primeBand5 : List PrimeBlock := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22, row23, row24, row25, row26, row27, row28, row29, row30, row31, row32, row33, row34, row35, row36, row37, row38, row39, row40, row41, row42, row43, row44, row45, row46, row47, row48, row49, row50, row51, row52, row53, row54, row55, row56, row57, row58, row59, row60, row61, row62, row63, row64, row65, row66, row67, row68, row69, row70, row71, row72, row73, row74, row75, row76, row77, row78, row79, row80, row81, row82, row83, row84, row85, row86, row87, row88, row89, row90, row91, row92, row93, row94]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem primeBand5_verified : ∀ b ∈ primeBand5, b.Numeric ∧ b.Counted := by
  exact primeBlock_cons checked0 ( primeBlock_cons checked1 ( primeBlock_cons checked2 ( primeBlock_cons checked3 ( primeBlock_cons checked4 ( primeBlock_cons checked5 ( primeBlock_cons checked6 ( primeBlock_cons checked7 ( primeBlock_cons checked8 ( primeBlock_cons checked9 ( primeBlock_cons checked10 ( primeBlock_cons checked11 ( primeBlock_cons checked12 ( primeBlock_cons checked13 ( primeBlock_cons checked14 ( primeBlock_cons checked15 ( primeBlock_cons checked16 ( primeBlock_cons checked17 ( primeBlock_cons checked18 ( primeBlock_cons checked19 ( primeBlock_cons checked20 ( primeBlock_cons checked21 ( primeBlock_cons checked22 ( primeBlock_cons checked23 ( primeBlock_cons checked24 ( primeBlock_cons checked25 ( primeBlock_cons checked26 ( primeBlock_cons checked27 ( primeBlock_cons checked28 ( primeBlock_cons checked29 ( primeBlock_cons checked30 ( primeBlock_cons checked31 ( primeBlock_cons checked32 ( primeBlock_cons checked33 ( primeBlock_cons checked34 ( primeBlock_cons checked35 ( primeBlock_cons checked36 ( primeBlock_cons checked37 ( primeBlock_cons checked38 ( primeBlock_cons checked39 ( primeBlock_cons checked40 ( primeBlock_cons checked41 ( primeBlock_cons checked42 ( primeBlock_cons checked43 ( primeBlock_cons checked44 ( primeBlock_cons checked45 ( primeBlock_cons checked46 ( primeBlock_cons checked47 ( primeBlock_cons checked48 ( primeBlock_cons checked49 ( primeBlock_cons checked50 ( primeBlock_cons checked51 ( primeBlock_cons checked52 ( primeBlock_cons checked53 ( primeBlock_cons checked54 ( primeBlock_cons checked55 ( primeBlock_cons checked56 ( primeBlock_cons checked57 ( primeBlock_cons checked58 ( primeBlock_cons checked59 ( primeBlock_cons checked60 ( primeBlock_cons checked61 ( primeBlock_cons checked62 ( primeBlock_cons checked63 ( primeBlock_cons checked64 ( primeBlock_cons checked65 ( primeBlock_cons checked66 ( primeBlock_cons checked67 ( primeBlock_cons checked68 ( primeBlock_cons checked69 ( primeBlock_cons checked70 ( primeBlock_cons checked71 ( primeBlock_cons checked72 ( primeBlock_cons checked73 ( primeBlock_cons checked74 ( primeBlock_cons checked75 ( primeBlock_cons checked76 ( primeBlock_cons checked77 ( primeBlock_cons checked78 ( primeBlock_cons checked79 ( primeBlock_cons checked80 ( primeBlock_cons checked81 ( primeBlock_cons checked82 ( primeBlock_cons checked83 ( primeBlock_cons checked84 ( primeBlock_cons checked85 ( primeBlock_cons checked86 ( primeBlock_cons checked87 ( primeBlock_cons checked88 ( primeBlock_cons checked89 ( primeBlock_cons checked90 ( primeBlock_cons checked91 ( primeBlock_cons checked92 ( primeBlock_cons checked93 ( primeBlock_cons checked94 (by simp)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem primeBand5_chain : primeChain 1048577 325121 primeBand5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem primeBand5_numerators : 10^6 * relNumerator primeBand5 ≤ 30694*2^64 ∧
    10^6 * absNumerator primeBand5 ≤ 69*2^64 := by constructor <;> decide +kernel

end LonelyRunner
