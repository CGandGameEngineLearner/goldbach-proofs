module
public import LadderCheck
public import LadderToQuadrillion_L2_27
public import LadderToQuadrillion_L2_28
public import LadderToQuadrillion_L2_29
public import LadderToQuadrillion_L3_13
public import LadderToQuadrillion_L3_14
@[expose] public section
namespace LadderToQuadrillion
open TestedLadder GoldbachLean.Saouter1998.Thm2
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem a1789 : Covers 148720972726277 156796015338497 := merge a1788 a1786 (by decide +kernel)
theorem a1793 : Covers 140741141594117 148821301257217 := merge a1792 a1790 (by decide +kernel)
theorem a1798 : Covers 132755019005957 140841470125057 := merge a1797 a1795 (by decide +kernel)
theorem a1802 : Covers 124771580772357 132855347536897 := merge a1801 a1799 (by decide +kernel)
theorem a1813 : Covers 110389941501957 118480796640257 := merge a1812 a1810 (by decide +kernel)
theorem a1818 : Covers 102405454692357 110490270032897 := merge a1817 a1815 (by decide +kernel)
theorem a1822 : Covers 94413921452037 102505783223297 := merge a1821 a1819 (by decide +kernel)
theorem a1828 : Covers 86430021844997 94514249982977 := merge a1827 a1825 (by decide +kernel)
end LadderToQuadrillion
