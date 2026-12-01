module
public import LadderCheck
public import LadderToQuadrillion_L1_64
public import LadderToQuadrillion_L1_65
public import LadderToQuadrillion_L1_66
public import LadderToQuadrillion_L1_67
public import LadderToQuadrillion_L1_68
public import LadderToQuadrillion_L2_26
public import LadderToQuadrillion_L2_27
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1770 : Covers 180662359293957 187151619449857 := merge a1769 a1768 (by decide +kernel)
theorem a1773 : Covers 172670280794117 177565957088257 := merge a1772 c8240 (by decide +kernel)
theorem a1778 : Covers 164685039009797 169575346594817 := merge a1777 c8320 (by decide +kernel)
theorem a1782 : Covers 156695686807557 161592705278977 := merge a1781 c8400 (by decide +kernel)
theorem a1788 : Covers 148720972726277 153607253779457 := merge a1787 c8480 (by decide +kernel)
theorem a1792 : Covers 140741141594117 145628261508097 := merge a1791 c8560 (by decide +kernel)
theorem a1797 : Covers 132755019005957 137645158818817 := merge a1796 c8640 (by decide +kernel)
theorem a1801 : Covers 124771580772357 129662433616897 := merge a1800 c8720 (by decide +kernel)
end LadderToQuadrillion
