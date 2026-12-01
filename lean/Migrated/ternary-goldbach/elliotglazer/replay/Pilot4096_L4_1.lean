module
public import LadderCheck
public import Pilot4096_L3_2
public import Pilot4096_L3_3
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a589 : Covers 99999885439535153157 99999898290463958017 := merge a588 a585 (by decide +kernel)
theorem a596 : Covers 99999872695394107397 99999885539863684097 := merge a595 a592 (by decide +kernel)
theorem a604 : Covers 99999859949407567877 99999872795722638337 := merge a603 a600 (by decide +kernel)
theorem a611 : Covers 99999847187734331397 99999860049736098817 := merge a610 a607 (by decide +kernel)
theorem a620 : Covers 99999834436798513157 99999847288062862337 := merge a619 a616 (by decide +kernel)
theorem a627 : Covers 99999821679655124997 99999834537127044097 := merge a626 a623 (by decide +kernel)
theorem a635 : Covers 99999808937024028677 99999821779983655937 := merge a634 a631 (by decide +kernel)
theorem a642 : Covers 99999796181893906437 99999809037352559617 := merge a641 a638 (by decide +kernel)
end Pilot4096
