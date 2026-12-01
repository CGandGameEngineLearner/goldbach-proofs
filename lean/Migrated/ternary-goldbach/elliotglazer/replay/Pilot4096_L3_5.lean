module
public import LadderCheck
public import Pilot4096_L2_10
public import Pilot4096_L2_11
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a680 : Covers 99999738821137661957 99999745294878893057 := merge a679 a678 (by decide +kernel)
theorem a683 : Covers 99999732437239201797 99999738921466192897 := merge a682 a681 (by decide +kernel)
theorem a687 : Covers 99999726059212767237 99999732537567732737 := merge a686 a685 (by decide +kernel)
theorem a690 : Covers 99999719682192965637 99999726159541298177 := merge a689 a688 (by decide +kernel)
theorem a695 : Covers 99999713296323182597 99999719782521496577 := merge a694 a693 (by decide +kernel)
theorem a698 : Covers 99999706920310013957 99999713396651713537 := merge a697 a696 (by decide +kernel)
theorem a702 : Covers 99999700545051820037 99999707020638544897 := merge a701 a700 (by decide +kernel)
theorem a705 : Covers 99999694166186524677 99999700645380350977 := merge a704 a703 (by decide +kernel)
end Pilot4096
