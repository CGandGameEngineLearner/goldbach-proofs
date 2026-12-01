module
public import LadderCheck
public import LadderToQuadrillion_L1_34
public import LadderToQuadrillion_L1_35
public import LadderToQuadrillion_L1_36
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1532 : Covers 560817003036677 564107854734337 := merge c4384 c4368 (by decide +kernel)
theorem a1533 : Covers 556026352893957 559322321642497 := merge c4432 c4416 (by decide +kernel)
theorem a1536 : Covers 552832516227077 556126681424897 := merge c4464 c4448 (by decide +kernel)
theorem a1537 : Covers 548044214894597 551336702370817 := merge c4512 c4496 (by decide +kernel)
theorem a1541 : Covers 544852433436677 548144543425537 := merge c4544 c4528 (by decide +kernel)
theorem a1542 : Covers 540067906977797 543357122896897 := merge c4592 c4576 (by decide +kernel)
theorem a1545 : Covers 536872224817157 540168235508737 := merge c4624 c4608 (by decide +kernel)
theorem a1546 : Covers 532079309750277 535376788448257 := merge c4672 c4656 (by decide +kernel)
end LadderToQuadrillion
