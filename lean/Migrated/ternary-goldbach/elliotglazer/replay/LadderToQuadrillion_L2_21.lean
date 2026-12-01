module
public import LadderCheck
public import LadderToQuadrillion_L1_51
public import LadderToQuadrillion_L1_52
public import LadderToQuadrillion_L1_53
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1669 : Covers 342015514509317 345314167612417 := merge c6576 c6560 (by decide +kernel)
theorem a1670 : Covers 337220712005637 340519490937857 := merge c6624 c6608 (by decide +kernel)
theorem a1673 : Covers 334022387433477 337321040536577 := merge c6656 c6640 (by decide +kernel)
theorem a1674 : Covers 329230940372997 332524895855617 := merge c6704 c6688 (by decide +kernel)
theorem a1678 : Covers 326037900623877 329331268903937 := merge c6736 c6720 (by decide +kernel)
theorem a1679 : Covers 321247460196357 324542841742337 := merge c6784 c6768 (by decide +kernel)
theorem a1682 : Covers 318052742725637 321347788727297 := merge c6816 c6800 (by decide +kernel)
theorem a1683 : Covers 313255046152197 316555167261697 := merge c6864 c6848 (by decide +kernel)
end LadderToQuadrillion
