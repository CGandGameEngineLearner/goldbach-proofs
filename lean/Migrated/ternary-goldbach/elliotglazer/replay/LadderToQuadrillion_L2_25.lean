module
public import LadderCheck
public import LadderToQuadrillion_L1_61
public import LadderToQuadrillion_L1_62
public import LadderToQuadrillion_L1_63
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1748 : Covers 215825516593157 219115403600897 := merge c7840 c7824 (by decide +kernel)
theorem a1749 : Covers 211029329969157 214327479755777 := merge c7888 c7872 (by decide +kernel)
theorem a1752 : Covers 207833983352837 211129658500097 := merge c7920 c7904 (by decide +kernel)
theorem a1753 : Covers 203039138906117 206336198173697 := merge c7968 c7952 (by decide +kernel)
theorem a1757 : Covers 199842701770757 203139467437057 := merge c8000 c7984 (by decide +kernel)
theorem a1758 : Covers 195045005197317 198344161616897 := merge c8048 c8032 (by decide +kernel)
theorem a1761 : Covers 191849155264517 195145333728257 := merge c8080 c8064 (by decide +kernel)
theorem a1762 : Covers 187051290918917 190348601844737 := merge c8128 c8112 (by decide +kernel)
end LadderToQuadrillion
