module
public import LadderCheck
public import Pilot4096_L2_6
public import Pilot4096_L2_7
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a616 : Covers 99999840815454093317 99999847288062862337 := merge a615 a614 (by decide +kernel)
theorem a619 : Covers 99999834436798513157 99999840915782624257 := merge a618 a617 (by decide +kernel)
theorem a623 : Covers 99999828055668293637 99999834537127044097 := merge a622 a621 (by decide +kernel)
theorem a626 : Covers 99999821679655124997 99999828155996824577 := merge a625 a624 (by decide +kernel)
theorem a631 : Covers 99999815305613279237 99999821779983655937 := merge a630 a629 (by decide +kernel)
theorem a634 : Covers 99999808937024028677 99999815405941810177 := merge a633 a632 (by decide +kernel)
theorem a638 : Covers 99999802555642150917 99999809037352559617 := merge a637 a636 (by decide +kernel)
theorem a641 : Covers 99999796181893906437 99999802655970681857 := merge a640 a639 (by decide +kernel)
end Pilot4096
