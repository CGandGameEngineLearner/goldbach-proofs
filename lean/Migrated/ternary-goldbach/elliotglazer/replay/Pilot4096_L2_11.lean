module
public import LadderCheck
public import Pilot4096_L1_22
public import Pilot4096_L1_23
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a693 : Covers 99999716489111273477 99999719782521496577 := merge c2832 c2816 (by decide +kernel)
theorem a694 : Covers 99999713296323182597 99999716589439804417 := merge c2864 c2848 (by decide +kernel)
theorem a696 : Covers 99999710106680819717 99999713396651713537 := merge c2896 c2880 (by decide +kernel)
theorem a697 : Covers 99999706920310013957 99999710207009350657 := merge c2928 c2912 (by decide +kernel)
theorem a700 : Covers 99999703739517632517 99999707020638544897 := merge c2960 c2944 (by decide +kernel)
theorem a701 : Covers 99999700545051820037 99999703839846163457 := merge c2992 c2976 (by decide +kernel)
theorem a703 : Covers 99999697355325571077 99999700645380350977 := merge c3024 c3008 (by decide +kernel)
theorem a704 : Covers 99999694166186524677 99999697455654102017 := merge c3056 c3040 (by decide +kernel)
end Pilot4096
