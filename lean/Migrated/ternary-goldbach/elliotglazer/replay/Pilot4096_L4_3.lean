module
public import LadderCheck
public import Pilot4096_L3_6
public import Pilot4096_L3_7
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a716 : Covers 99999681423094054917 99999694266515055617 := merge a715 a712 (by decide +kernel)
theorem a723 : Covers 99999668669389996037 99999681523422585857 := merge a722 a719 (by decide +kernel)
theorem a731 : Covers 99999655924074545157 99999668769718526977 := merge a730 a727 (by decide +kernel)
theorem a738 : Covers 99999643173012897797 99999656024403076097 := merge a737 a734 (by decide +kernel)
theorem a747 : Covers 99999630427697446917 99999643273341428737 := merge a746 a743 (by decide +kernel)
theorem a754 : Covers 99999617680704274437 99999630528025977857 := merge a753 a750 (by decide +kernel)
theorem a762 : Covers 99999604927922962437 99999617781032805377 := merge a761 a758 (by decide +kernel)
theorem a769 : Covers 99999592175351365637 99999605028251493377 := merge a768 a765 (by decide +kernel)
end Pilot4096
