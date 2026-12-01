module
public import LadderCheck
public import Pilot4096_L1_20
public import Pilot4096_L1_21
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a678 : Covers 99999742010905853957 99999745294878893057 := merge c2576 c2560 (by decide +kernel)
theorem a679 : Covers 99999738821137661957 99999742111234384897 := merge c2608 c2592 (by decide +kernel)
theorem a681 : Covers 99999735631746957317 99999738921466192897 := merge c2640 c2624 (by decide +kernel)
theorem a682 : Covers 99999732437239201797 99999735732075488257 := merge c2672 c2656 (by decide +kernel)
theorem a685 : Covers 99999729248729300997 99999732537567732737 := merge c2704 c2688 (by decide +kernel)
theorem a686 : Covers 99999726059212767237 99999729349057831937 := merge c2736 c2720 (by decide +kernel)
theorem a688 : Covers 99999722870828695557 99999726159541298177 := merge c2768 c2752 (by decide +kernel)
theorem a689 : Covers 99999719682192965637 99999722971157226497 := merge c2800 c2784 (by decide +kernel)
end Pilot4096
