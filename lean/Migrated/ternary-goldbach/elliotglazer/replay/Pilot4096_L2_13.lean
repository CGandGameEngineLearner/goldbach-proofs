module
public import LadderCheck
public import Pilot4096_L1_26
public import Pilot4096_L1_27
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a725 : Covers 99999665475846930437 99999668769718526977 := merge c3344 c3328 (by decide +kernel)
theorem a726 : Covers 99999662290860244997 99999665576175461377 := merge c3376 c3360 (by decide +kernel)
theorem a728 : Covers 99999659106922135557 99999662391188775937 := merge c3408 c3392 (by decide +kernel)
theorem a729 : Covers 99999655924074545157 99999659207250666497 := merge c3440 c3424 (by decide +kernel)
theorem a732 : Covers 99999652742107758597 99999656024403076097 := merge c3472 c3456 (by decide +kernel)
theorem a733 : Covers 99999649558505193477 99999652842436289537 := merge c3504 c3488 (by decide +kernel)
theorem a735 : Covers 99999646359048159237 99999649658833724417 := merge c3536 c3520 (by decide +kernel)
theorem a736 : Covers 99999643173012897797 99999646459376690177 := merge c3568 c3552 (by decide +kernel)
end Pilot4096
