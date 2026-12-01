module
public import LadderCheck
public import Pilot4096_L1_14
public import Pilot4096_L1_15
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a629 : Covers 99999818491354939397 99999821779983655937 := merge c1808 c1792 (by decide +kernel)
theorem a630 : Covers 99999815305613279237 99999818591683470337 := merge c1840 c1824 (by decide +kernel)
theorem a632 : Covers 99999812118781100037 99999815405941810177 := merge c1872 c1856 (by decide +kernel)
theorem a633 : Covers 99999808937024028677 99999812219109630977 := merge c1904 c1888 (by decide +kernel)
theorem a636 : Covers 99999805743648735237 99999809037352559617 := merge c1936 c1920 (by decide +kernel)
theorem a637 : Covers 99999802555642150917 99999805843977266177 := merge c1968 c1952 (by decide +kernel)
theorem a639 : Covers 99999799367635566597 99999802655970681857 := merge c2000 c1984 (by decide +kernel)
theorem a640 : Covers 99999796181893906437 99999799467964097537 := merge c2032 c2016 (by decide +kernel)
end Pilot4096
