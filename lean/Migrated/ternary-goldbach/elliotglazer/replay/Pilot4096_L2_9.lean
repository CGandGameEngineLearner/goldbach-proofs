module
public import LadderCheck
public import Pilot4096_L1_18
public import Pilot4096_L1_19
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a662 : Covers 99999767502920876037 99999770787061687297 := merge c2320 c2304 (by decide +kernel)
theorem a663 : Covers 99999764311642734597 99999767603249406977 := merge c2352 c2336 (by decide +kernel)
theorem a665 : Covers 99999761129550118917 99999764411971265537 := merge c2384 c2368 (by decide +kernel)
theorem a666 : Covers 99999757942298509317 99999761229878649857 := merge c2416 c2400 (by decide +kernel)
theorem a669 : Covers 99999754757060165637 99999758042627040257 := merge c2448 c2432 (by decide +kernel)
theorem a670 : Covers 99999751575806410757 99999754857388696577 := merge c2480 c2464 (by decide +kernel)
theorem a672 : Covers 99999748381256712197 99999751676134941697 := merge c2512 c2496 (by decide +kernel)
theorem a673 : Covers 99999745194550362117 99999748481585243137 := merge c2544 c2528 (by decide +kernel)
end Pilot4096
