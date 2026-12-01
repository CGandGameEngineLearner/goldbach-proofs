module
public import LadderCheck
public import LadderToQuadrillion_L1_53
public import LadderToQuadrillion_L1_54
public import LadderToQuadrillion_L1_55
public import LadderToQuadrillion_L1_56
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1689 : Covers 310062090289157 313355374683137 := merge c6896 c6880 (by decide +kernel)
theorem a1690 : Covers 305269636595717 308562920989697 := merge c6944 c6928 (by decide +kernel)
theorem a1693 : Covers 302070179561477 305369965126657 := merge c6976 c6960 (by decide +kernel)
theorem a1694 : Covers 297278229184517 300572226610177 := merge c7024 c7008 (by decide +kernel)
theorem a1698 : Covers 294080659587077 297378557715457 := merge c7056 c7040 (by decide +kernel)
theorem a1699 : Covers 289295420096517 292585013502977 := merge c7104 c7088 (by decide +kernel)
theorem a1702 : Covers 286103345037317 289395748627457 := merge c7136 c7120 (by decide +kernel)
theorem a1703 : Covers 281313701527557 284606818149377 := merge c7184 c7168 (by decide +kernel)
end LadderToQuadrillion
