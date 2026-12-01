module
public import LadderCheck
public import Pilot4096_L1_30
public import Pilot4096_L1_31
@[expose] public section
namespace Pilot4096
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a756 : Covers 99999614496556449797 99999617781032805377 := merge c3856 c3840 (by decide +kernel)
theorem a757 : Covers 99999611312744169477 99999614596884980737 := merge c3888 c3872 (by decide +kernel)
theorem a759 : Covers 99999608117649211397 99999611413072700417 := merge c3920 c3904 (by decide +kernel)
theorem a760 : Covers 99999604927922962437 99999608217977742337 := merge c3952 c3936 (by decide +kernel)
theorem a763 : Covers 99999601733582979077 99999605028251493377 := merge c3984 c3968 (by decide +kernel)
theorem a764 : Covers 99999598549477097477 99999601833911510017 := merge c4016 c4000 (by decide +kernel)
theorem a766 : Covers 99999595361218854917 99999598649805628417 := merge c4048 c4032 (by decide +kernel)
theorem a767 : Covers 99999592175351365637 99999595461547385857 := merge c4080 c4064 (by decide +kernel)
end Pilot4096
