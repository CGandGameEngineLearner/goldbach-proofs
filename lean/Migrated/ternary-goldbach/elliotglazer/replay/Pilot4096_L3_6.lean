module
public import LadderCheck
public import Pilot4096_L2_12
public import Pilot4096_L2_13
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a712 : Covers 99999687801078546437 99999694266515055617 := merge a711 a710 (by decide +kernel)
theorem a715 : Covers 99999681423094054917 99999687901407077377 := merge a714 a713 (by decide +kernel)
theorem a719 : Covers 99999675049555525637 99999681523422585857 := merge a718 a717 (by decide +kernel)
theorem a722 : Covers 99999668669389996037 99999675149884056577 := merge a721 a720 (by decide +kernel)
theorem a727 : Covers 99999662290860244997 99999668769718526977 := merge a726 a725 (by decide +kernel)
theorem a730 : Covers 99999655924074545157 99999662391188775937 := merge a729 a728 (by decide +kernel)
theorem a734 : Covers 99999649558505193477 99999656024403076097 := merge a733 a732 (by decide +kernel)
theorem a737 : Covers 99999643173012897797 99999649658833724417 := merge a736 a735 (by decide +kernel)
end Pilot4096
