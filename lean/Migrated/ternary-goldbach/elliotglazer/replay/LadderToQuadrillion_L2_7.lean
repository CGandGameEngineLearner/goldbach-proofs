module
public import LadderCheck
public import LadderToQuadrillion_L1_17
public import LadderToQuadrillion_L1_18
public import LadderToQuadrillion_L1_19
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1395 : Covers 779607838031877 782906575021057 := merge c2192 c2176 (by decide +kernel)
theorem a1396 : Covers 774820627218437 778114792416257 := merge c2240 c2224 (by decide +kernel)
theorem a1399 : Covers 771623854538757 774920955749377 := merge c2272 c2256 (by decide +kernel)
theorem a1400 : Covers 766833665769477 770128040682497 := merge c2320 c2304 (by decide +kernel)
theorem a1404 : Covers 763636809203717 766933994300417 := merge c2352 c2336 (by decide +kernel)
theorem a1405 : Covers 758848675643397 762141372834817 := merge c2400 c2384 (by decide +kernel)
theorem a1408 : Covers 755656097267717 758949004174337 := merge c2432 c2416 (by decide +kernel)
theorem a1409 : Covers 750863895232517 754159780094977 := merge c2480 c2464 (by decide +kernel)
end LadderToQuadrillion
